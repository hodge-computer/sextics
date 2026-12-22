import Proposal.Components
import Proposal.Mean

/-!
Each of the four frame coefficients has a polynomial numerator on the
quadratic cover. Take their means with the same norm denominator.

Prepared with OpenAI ChatGPT assistance.
-/
noncomputable section
namespace Reflection408
open HodgeComputer MvPolynomial HodgeSubmission

private theorem sheetScaled {v : K → K} {n : ℤ} (h : Sheet φ n v (fun _ => 0)) :
    Sheet φ (7+n) (scaled v) (fun _ => 0) := by
  have s := ((((Sheet.var φ 5).mul ((Sheet.var φ 0).pow 6)).neg.div 24).mul h)
  exact s.transfer (fun _ _ => by simp [scaled]) (fun _ _ => by simp)

private theorem sj : Sheet φ 205 vJ (fun _ => 0) := sheetScaled (sheetNC φ inj)
private theorem sb : Sheet φ 204 vB (fun _ => 0) := sheetScaled (sheetNB φ inj)
private theorem st : Sheet φ 204 vT (fun _ => 0) := sheetScaled (sheetND φ inj)

private theorem si : Sheet φ 210 vI (fun _ => 0) := by
  have x := Sheet.var φ 0
  have y := Sheet.var φ 1
  have t := Sheet.var φ 5
  have r := Sheet.root φ
  have c := (x.pow 3).mul ((Sheet.var φ 3).mul (Sheet.var φ 4))
  have three : Sheet φ 0 (fun _ => 3) (fun _ => 3) := by simpa using Sheet.int φ 3
  have u := ((t.neg.mul c).mul (sheetH φ inj)).div 2
  have v := (((t.mul (x.pow 6)).mul (sheetNA φ inj))).div 24
  have j := ((((three.mul r).mul (y.pow 2)).add (c.div 2)).mul sj)
  have b := ((c.mul y).div 2).mul sb
  have q := (((r.pow 2).sub (r.mul (y.pow 3))).sub ((c.mul y).div 4)).mul st
  refine (((((u.sub v).add j).add b).add q).neg.div 3).transfer ?_ ?_
  · intro z _
    simp only [vI, id, Nat.cast_ofNat]
    ring
  · intro z _
    simp [base]

theorem assemble (works : ∀ r : K, r^2 = -φ g → vH φ r ≠ 0 →
    Works (vI r/(φ g*vH φ r)) (vJ r/vH φ r) (vB r/vH φ r) (vT r/vH φ r)) :
    HasCertificate F HodgeSubmission.q A := by
  have hl := sheetH φ inj
  obtain ⟨D,hd,hn,hp,he⟩ := hl.norm
  have hne := (map_ne_zero_iff φ inj).mpr hn
  have ⟨ha,hb⟩ := mul_ne_zero_iff.mp (he ▸ hne : vH φ R * vH φ (-R) ≠ 0)
  obtain ⟨M,hm,em⟩ := si.mean hl hne he
  obtain ⟨J,hj,ej⟩ := sj.mean hl hne he
  obtain ⟨B,hB,eB⟩ := sb.mean hl hne he
  obtain ⟨T,ht,et⟩ := st.mean hl hne he
  refine descend D M J B T hd hm hj hB ht hn hp _ _ _ _ _ _ _ _
    (works R root_eq ha) (works (-R) (by simpa using root_eq) hb) ?_ ej eB et
  rw [mul_comm (φ g), ← div_div, em]
  ring

end Reflection408
