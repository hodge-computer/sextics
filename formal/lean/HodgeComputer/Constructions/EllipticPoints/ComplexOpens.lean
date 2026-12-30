import HodgeComputer.Constructions.EllipticPoints.ComplexPoints
import HodgeComputer.Constructions.EllipticPoints.Gradient

/-!
# Complex loci of Zariski opens

Each Zariski open gives an open in the usual topology on X(ℂ).
Nonempty Zariski opens contain complex points by the Nullstellensatz.
-/

noncomputable section
namespace EllipticPoints.Projective
open AlgebraicGeometry MvPolynomial TopologicalSpace

def complexLine (x : Vector) (hn : x ≠ 0) (hx : equation x = 0) : Points :=
  ⟨Projectivization.mk ℂ x hn,by
    rw [← eval_F, ← not_ne_iff, eval_rep_ne homogeneous, eval_F]
    exact not_ne_iff.mpr hx⟩

theorem line_mem (x : Vector) (hn : x ≠ 0) (hx : equation x = 0)
    {p : P} {n : ℕ} (hp : p.IsHomogeneous n) :
    complexLine x hn hx ∈ complexOpen (patch (q p)) ↔ aeval x p ≠ 0 :=
  (complex_patch _ hp).trans (eval_rep_ne hp x hn)

theorem section_exists_point (s : Section) : (complexOpen s.complement).Nonempty := by
  have hrad : s.poly ∉ I.radical := by
    intro h
    obtain ⟨k,hk⟩ := h
    exact s.nonzero (Ideal.Quotient.eq_zero_iff_mem.mpr (prime_I.mem_of_pow_mem k hk))
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff] at hrad
  push Not at hrad
  obtain ⟨x,hx,h⟩ := hrad
  have he : equation x = 0 := by
    rw [← eval_F]
    exact hx F (Ideal.subset_span (Set.mem_singleton _))
  have hn : x ≠ 0 := by
    rintro rfl
    have hl := eval_scale s.homogeneous (0 : ℂ) (0 : Vector)
    rw [zero_smul, zero_pow s.pos.ne', zero_mul] at hl
    exact h hl
  exact ⟨_,(line_mem x hn he s.homogeneous).mpr h⟩

theorem complexOpen_nonempty {V : X.Opens} (h : V ≠ ⊥) :
    (complexOpen V).Nonempty := by
  obtain ⟨s,hs⟩ := refine_open h
  exact (section_exists_point s).mono
    (complexOpen_mono (hs.trans (inf_le_left.trans inf_le_left)))

theorem homogeneous_neighborhood {V : X.Opens} {z : X} (hz : z ∈ V) :
    ∃ (n : ℕ) (p : P), p.IsHomogeneous n ∧ z ∈ patch (q p) ∧ patch (q p) ≤ V := by
  obtain ⟨_,⟨f,rfl⟩,hf,hle⟩ :=
    (ProjectiveSpectrum.isTopologicalBasis_basic_opens grade).exists_subset_of_mem_open hz V.isOpen
  change z ∈ Proj.basicOpen grade f at hf
  rw [Proj.basicOpen_eq_iSup_proj] at hf
  obtain ⟨n,hn⟩ := Opens.mem_iSup.mp hf
  let b := GradedRing.proj grade n f
  have hb : b ∈ grade n := (DirectSum.decompose grade f n).property
  obtain ⟨p,hp,he⟩ := hb
  change q p = b at he
  refine ⟨n,p,hp,by rw [he]; exact hn,?_⟩
  rw [he]
  apply le_trans _ (show patch f ≤ V from hle)
  unfold patch
  rw [Proj.basicOpen_eq_iSup_proj grade f]
  exact le_iSup (fun i => Proj.basicOpen grade (GradedRing.proj grade i f)) n

theorem complexOpen_isOpen (V : X.Opens) : IsOpen (complexOpen V) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro z hz
  obtain ⟨n,p,hp,hm,hle⟩ := homogeneous_neighborhood (V := V) (z := pointOf z) hz
  refine ⟨complexOpen (patch (q p)),complexOpen_mono hle,?_,hm⟩
  have he : complexOpen (patch (q p)) =
      Subtype.val ⁻¹' {z : Plane | aeval z.rep p ≠ 0} :=
    Set.ext fun w => complex_patch w hp
  rw [he]
  exact (projective_open hp).preimage continuous_subtype_val

theorem pointOf_continuous : Continuous pointOf :=
  continuous_def.mpr fun U hU => complexOpen_isOpen ⟨U,hU⟩

end EllipticPoints.Projective
