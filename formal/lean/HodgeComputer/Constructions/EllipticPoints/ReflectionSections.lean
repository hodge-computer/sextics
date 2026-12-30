import HodgeComputer.Constructions.EllipticPoints.ReflectionScheme
import HodgeComputer.Constructions.EllipticPoints.ReflectionForms
import HodgeComputer.Constructions.EllipticPoints.GlobalResidue

/-!
# The involution on the sections of the residue cocycle

The pullback of a normalized coordinate xⱼ/xᵢ picks up the product of
two signs. Frame independence accounts for the common factor εᵢ.
-/

noncomputable section
namespace EllipticPoints.Projective.Reflection
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham
variable {V : X.Opens} {i : Index} {u v : Slot}
local instance (z : X) : z.asHomogeneousIdeal.toIdeal.IsPrime := z.isPrime

theorem read_frame (hi : V ≤ patch (c i)) (h : V ≤ ι ⁻¹ᵁ V) (z : V) (j : Index) :
    atPrime z (secPullback overBase h (frame hi j)) =
      Localization.mk (g (c j)) (den (f := g (c i)) (fun _ hx => hi (h hx)) z) := by
  let t : z.val.asHomogeneousIdeal.toIdeal.primeCompl :=
    ⟨g (c i ^ 1),by rw [pow_one]; exact hi (h z.property)⟩
  change Localization.mk (g (c j)) t = _
  congr 1
  apply Subtype.ext
  simp [t]

theorem pull_frame (hi : V ≤ patch (c i)) (h : V ≤ ι ⁻¹ᵁ V) :
    secPullback overBase h ∘ frame hi = (ε i : Sec base V) • changeSign (frame hi) := by
  funext j
  apply ext_prime
  intro z
  rw [Function.comp_apply,read_frame,Pi.smul_apply,smul_eq_mul,changeSign,map_mul,
    map_mul,value_frame]
  have e (k : Index) : atPrime z (ε k) = Localization.mk (ε k) 1 := by
    rw [Localization.mk_one_eq_algebraMap]
    unfold ε
    split <;> simp
  rw [e, e, Localization.mk_mul, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1,?_⟩
  simp only [Submonoid.coe_one,one_mul,den,g_c]
  unfold ε
  split <;> split <;> ring

theorem pull_vertex (hi : V ≤ patch (c i)) (hu : V ≤ atlas.open_ u) (h : V ≤ ι ⁻¹ᵁ V) :
    deRhamMap (secPullback overBase h) 4 (localVertex hi hu) = localVertex hi hu := by
  let φ := secPullback overBase h
  have ha := inverse_normal hi (normal_le hu)
  have he := congrArg φ ha
  rw [map_mul,grad_map,map_one] at he
  rw [localVertex,vertex_map,pull_frame]
  rw [show φ ∘ frame hi = _ from pull_frame hi h] at he
  exact (vertex_scale (ε_unit i) (inverse_sign _ ha) he).trans (vertex_fixed _ _ _)

theorem pull_edge (hi : V ≤ patch (c i)) (hu : V ≤ atlas.open_ u)
    (hv : V ≤ atlas.open_ v) (h : V ≤ ι ⁻¹ᵁ V) :
    deRhamMap (secPullback overBase h) 3 (localEdge hi hu hv) = localEdge hi hu hv := by
  let φ := secPullback overBase h
  have ha := inverse_normal hi (normal_le hu)
  have hb := inverse_normal hi (normal_le hv)
  have he := congrArg φ ha
  have hf := congrArg φ hb
  rw [map_mul,grad_map,map_one,show φ ∘ frame hi = _ from pull_frame hi h] at he hf
  rw [localEdge,edge_map,pull_frame]
  exact (edge_scale (ε_unit i) (inverse_sign _ ha) he (inverse_sign _ hb) hf).trans
    (edge_fixed _ _ _ _ _)

end EllipticPoints.Projective.Reflection
