import HodgeComputer.Constructions.StrictCertificate.Cut

/-!
# Vanishing of the low-degree defect

A change of polynomial representatives modulo F changes the cleared
defect by a multiple of F². The remainders have defect of degree at
most eleven in the chosen direction, so the defect vanishes.
Prepared with OpenAI Codex.
-/

noncomputable section
namespace StrictCertificate.Defect

open MvPolynomial HodgeTestbed StrictCertificate.DirectionalOrder StrictCertificate.Division StrictCertificate.Axis

variable {k : Type*} [Field k] {F A D E : P k} {N R : I → P k}

theorem scale (F A D H : P k) (N : I → P k) :
    clearedDefect F A (H*D) (fun i => H*N i) = H^2 * clearedDefect F A D N := by
  rw [clearedDefect, directional_mul, divergenceNumerator_mul, clearedDefect]
  ring

theorem dir_add (p : P k) (N R : I → P k) :
    directional p (fun i => N i + R i) = directional p N + directional p R := by
  simp only [directional, mul_add, Finset.sum_add_distrib]

theorem div_add (N R : I → P k) :
    divergence (fun i => N i + R i) = divergence N + divergence R := by
  simp only [divergence, map_add, Finset.sum_add_distrib]

theorem change (F A D : P k) (N H : I → P k) :
    clearedDefect F A D (fun i => N i + F*H i) =
      clearedDefect F A D N + F^2 * divergenceNumerator D H := by
  simp only [clearedDefect, divergenceNumerator, dir_add, directional_mul, div_add,
    divergence_mul]
  ring

theorem carry (h : F^2 ∣ clearedDefect F A D N) (hp : IsRelPrime F D)
    (hc : ∀ i, F ∣ D*R i - E*N i) : F^2 ∣ clearedDefect F A E R := by
  choose H hH using hc
  have he : (fun i => D*R i) = (fun i => E*N i+F*H i) :=
    funext fun i => by rw [← hH i]; ring
  apply (hp.pow (m := 2) (n := 2)).dvd_of_dvd_mul_left
  rw [← scale, he, mul_comm D E, change, scale]
  exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)

theorem normal_bound (hf : F.IsHomogeneous 6) (hr : ∀ i, Bound (axis k) (R i) 5) :
    Bound (axis k) (directional F R) 10 :=
  Bound.sum _ fun i _ => (upper (ResidueCalculus.pderiv_isHomogeneous hf i)).mul (hr i)

theorem div_bound (he : Fixed (axis k) E) (hr : ∀ i, Bound (axis k) (R i) 5) :
    Bound (axis k) (divergenceNumerator E R) 5 := by
  have hv : Bound (axis k) (divergence R) 5 :=
    Bound.sum _ fun i _ => partial_bound (hr i) i
  have hn : Bound (axis k) (directional E R) 5 :=
    Bound.sum _ fun i _ => (partial_bound he.degree.bound i).mul (hr i)
  exact (he.degree.bound.mul hv).sub hn

theorem bound (hf : F.IsHomogeneous 6) (ha : A.IsHomogeneous 6)
    (he : Fixed (axis k) E) (hr : ∀ i, Bound (axis k) (R i) 5) :
    Bound (axis k) (clearedDefect F A E R) 11 := by
  have ht := (upper ha).mul (he.mul he).degree.bound
  rw [← sq] at ht
  have hn := he.degree.bound.mul (normal_bound hf hr)
  exact ((ht.mono (by decide : 6+0 ≤ 11)).sub (hn.mono (by decide))).add
    ((upper hf).mul (div_bound he hr))

theorem vanish [CharZero k] (hf : F.IsHomogeneous 6) (ha : A.IsHomogeneous 6)
    (hdeg : Degree (axis k) F 6) (hm : ∀ i, Bound (axis k) (R i) 5)
    (he : Fixed (axis k) E) (h : F^2 ∣ clearedDefect F A E R) :
    clearedDefect F A E R = 0 :=
  (hdeg.pow 2).vanish (finite k) (bound hf ha he hm) (by decide) h

end StrictCertificate.Defect
end
