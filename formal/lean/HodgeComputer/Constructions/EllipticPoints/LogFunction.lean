import HodgeComputer.Constructions.EllipticPoints.LogReduction

/-!
# A logarithmic exact one-form has zero residue

The degree-zero column of a total cochain needs a separate argument.
If the derivative of a function in A[1/f] has at most a simple pole,
its leading polar coefficient is divisible by f, so the function is regular.
-/

noncomputable section
namespace EllipticPoints.Poincare
open HodgeComputer.CechDeRham Interior

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

theorem interior_zero (D : Derivation ℂ A A) (x : Ω A 0) : contract D x.val = 0 := by
  obtain ⟨x,h⟩ := x
  change x ∈ power A 0 at h
  change contract D x = 0
  unfold power at h
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree A 0] at h
  refine Submodule.span_induction ?_ (map_zero _) ?_ ?_ h
  · rintro _ ⟨v,rfl⟩
    simp [contract]
  · intro a b _ _ ha hb
    rw [map_add,ha,hb,add_zero]
  · intro r a _ ha
    rw [map_smul,ha,smul_zero]

theorem contract_scalar (D : Derivation ℂ A A) (f : A) (hf : D f = 1) (x : Ω A 0) :
    interior D (wedge f x) = x := by
  apply Subtype.ext
  change contract D (dx f * x.val) = _
  rw [contract_dx,hf,one_smul,interior_zero,mul_zero,sub_zero]

namespace Patch
variable (T : Patch A B) {ω : Ω B 0}

theorem regular_function (hd : T.Simple (d ω)) :
    ∃ γ, ω = deRhamMap T.j 0 γ := by
  obtain ⟨n,hn⟩ := T.fraction _ ω
  induction n with
  | zero =>
    obtain ⟨γ,hγ⟩ := hn
    rw [pow_zero,one_smul] at hγ
    exact ⟨_,hγ⟩
  | succ n ih =>
    obtain ⟨γ,hγ⟩ := hn
    obtain ⟨κ,hκ⟩ := hd
    have h : (n+1 : ℕ) • wedge T.f γ = T.f • (d γ - T.f^n • κ) := by
      apply T.inj
      rw [map_nsmul,wedge_map,← hγ,wedge_mul,deRhamMap_smul,map_sub,← d_map,
        ← hγ,diff_pow,deRhamMap_smul,map_pow,← hκ,smul_smul (T.j T.f ^ n),← pow_succ,
        add_sub_cancel_right,smul_comm (T.j T.f) (n+1 : ℕ),smul_smul,← pow_succ']
    have h' := congrArg (divNat n) h
    rw [divNat_mul,divNat,smul_comm _ T.f] at h'
    have he := congrArg (interior T.D) h'
    rw [contract_scalar T.D T.f T.normal,interior_mul] at he
    apply ih
    refine ⟨interior T.D (divNat n (d γ - T.f^n • κ)),T.unit.smul_left_cancel.mp ?_⟩
    rw [smul_smul,← pow_succ',hγ,← deRhamMap_smul]
    exact congrArg (deRhamMap T.j 0) he

theorem log_function {C : Type} [CommRing C] [Algebra ℂ C]
    (r : A →ₐ[ℂ] C) (hr : r T.f = 0) {a : Ω A 0} {b : Ω A 1}
    (h : Log T.j T.f (d ω) a b) : deRhamMap r 0 a = 0 := by
  obtain ⟨γ,rfl⟩ := T.regular_function (ω := ω) ⟨_,h⟩
  rw [d_map] at h
  exact (h.unique (Log.regular T.j _ _) (T.inj _) r hr T.D T.normal).trans (map_zero _)

end Patch
end EllipticPoints.Poincare
