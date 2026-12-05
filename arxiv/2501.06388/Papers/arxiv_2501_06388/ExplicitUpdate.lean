module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hunter, Eirik Endeve, M. Paul Laiu,
   Yulong Xing, "Realizability-Preserving Discontinuous Galerkin Method for Spectral Two-Moment
   Radiation Transport in Special Relativity", arXiv:2501.06388,
   https://arxiv.org/abs/2501.06388. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06388.DGQuadrature
import Mathlib.Topology.Order.IntermediateValue

/-!
# Explicit Stage Realizability (Lemmas 7–10, Proposition 5) and Limiter (Section 4.4)

Formalization of Sections 4.3–4.4 of Hunter, Endeve, Laiu, and Xing (`arXiv:2501.06388`), under
standard Lean axioms: Lemmas 7–10, Proposition 5 (explicit stage realizability under the CFL
time-step condition), and the two-step realizability-enforcing limiter.
-/

namespace Papers.arxiv_2501_06388

open scoped BigOperators Polynomial RealInnerProductSpace
open MeasureTheory

public section
noncomputable section

/-! ### Section 4: Realizability of Explicit Stage Updates (Lemmas 7–10 and Proposition 5) -/

/-- **Lemma 7** (`lem:Ui_realizable`): A convex combination of realizable Eulerian updates
`U_K^{(ij)}` with Shu–Osher weights `c_{ij} ≥ 0`, `∑_{j ≤ i} c_{ij} = 1` is realizable and
Eulerian. -/
theorem lemma_Ui_realizable {s : ℕ} (S : ShuOsherIMEX s) (i : Fin s)
    (U_ij : Fin s → MomentPair)
    (hR : ∀ j : Fin s, j ≤ i → IsRealizable (U_ij j))
    (hE : ∀ j : Fin s, j ≤ i → IsEulerianMoment (U_ij j)) :
    IsRealizable (uStageExplicit S i U_ij) ∧ IsEulerianMoment (uStageExplicit S i U_ij) := by
  rw [uStageExplicit_def]
  have hpos : ∃ j₀ ∈ Finset.univ.filter (· ≤ i), 0 < S.c i j₀ ∧ IsRealizable (U_ij j₀) := by
    by_contra hall; push Not at hall
    have hle : ∑ j ∈ Finset.univ.filter (· ≤ i), S.c i j ≤ 0 := Finset.sum_nonpos fun j hj =>
      le_of_not_gt fun hc => hall j hj hc (hR j (Finset.mem_filter.mp hj).2)
    linarith [S.c_rowSum i]
  exact realizable_sum_eulerian (Finset.univ.filter (· ≤ i)) (S.c i) U_ij
    (fun j _ => S.c_nonneg i j) (fun j hj => hE j (Finset.mem_filter.mp hj).2)
    (fun j hj => (hR j (Finset.mem_filter.mp hj).2).toClosure) hpos

private lemma space_endpoint_splitting {w γ a : ℝ} (ha : a ≠ 0)
    (U0 Um ULo UHi F0 Fm FLo FHi : MomentPair) :
    w • U0 + w • Um - (γ * w * a⁻¹) • (numFluxSpace a Um UHi Fm FHi -
        numFluxSpace a ULo U0 FLo F0) =
      ((1 - γ) * w) • U0 + ((1 - γ) * w) • Um +
        (γ * w) • ((1 / 2 : ℝ) • (UHi - a⁻¹ • FHi) + (1 / 2 : ℝ) • (Um - a⁻¹ • Fm) +
          (1 / 2 : ℝ) • (ULo + a⁻¹ • FLo) + (1 / 2 : ℝ) • (U0 + a⁻¹ • F0)) := by
  rw [numFluxSpace_def]; dsimp only
  have haa : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
  ext
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    linear_combination (1 / 2 : ℝ) * γ * w * (UHi.1 - Um.1 - U0.1 + ULo.1) * haa
  · rename_i μ
    simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination (1 / 2 : ℝ) * γ * w * (UHi.2 μ - Um.2 μ - U0.2 μ + ULo.2 μ) * haa

/-- **Lemma 8** (`lem:Gamma:realizable_space`): The 1D spatial operator `\Gamma^\ell` is strictly
realizable and Eulerian under `\gamma_{ij}^\ell ≤ 1`. -/
theorem lemma_Gamma_realizable_space {d m_x : ℕ} (hm : 1 ≤ m_x) (dir : Fin 3)
    {cHat dt dx a : ℝ} (hcHat : 0 ≤ cHat) (hdt : 0 ≤ dt) (hdx : 0 < dx) (ha : 1 ≤ a)
    {v : Fin (m_x + 1) → Vec3} {ε : ℝ} (hε : 0 < ε)
    {f : Fin (m_x + 1) → Sphere2 → ℝ}
    (hv : ∀ q, ‖v q‖ < 1) (hf : ∀ q, IsRealizableDist (f q))
    {vLo vHi : Vec3} (hvLo : ‖vLo‖ < 1) (hvHi : ‖vHi‖ < 1)
    {fLo fHi : Sphere2 → ℝ} (hfLo : IsRealizableDist fLo) (hfHi : IsRealizableDist fHi)
    (hcfl : ((d + 1 : ℝ) * cHat * dt * a) /
      ((Quadrature.gaussLobattoUnitRule m_x).weights (Fin.last m_x) * dx) ≤ 1) :
    let U := fun q => momentU (v q) ε (f q)
    let fHatLo := numFluxSpace a (momentU vLo ε fLo) (U 0)
      (spatialFlux vLo ε fLo dir) (spatialFlux (v 0) ε (f 0) dir)
    let fHatHi := numFluxSpace a (U (Fin.last m_x)) (momentU vHi ε fHi)
      (spatialFlux (v (Fin.last m_x)) ε (f (Fin.last m_x)) dir) (spatialFlux vHi ε fHi dir)
    IsRealizable (gammaSpace d m_x cHat dt dx U fHatLo fHatHi) ∧
      IsEulerianMoment (gammaSpace d m_x cHat dt dx U fHatLo fHatHi) := by
  dsimp only
  set w := (Quadrature.gaussLobattoUnitRule m_x).weights
  have hw_pos : ∀ q, 0 < w q := Quadrature.isPositive_gaussLobattoUnitRule hm
  have hw_sym : w 0 = w (Fin.last m_x) := gaussLobattoUnitRule_weights_zero_eq_last hm
  have hw_last_pos : 0 < w (Fin.last m_x) := hw_pos (Fin.last m_x)
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  set γ : ℝ := ((d + 1 : ℝ) * cHat * dt * a) / (w (Fin.last m_x) * dx)
  have hγ_nn : 0 ≤ γ := div_nonneg (by positivity) (mul_pos hw_last_pos hdx).le
  set U := fun q => momentU (v q) ε (f q)
  set fHatLo := numFluxSpace a (momentU vLo ε fLo) (U 0)
    (spatialFlux vLo ε fLo dir) (spatialFlux (v 0) ε (f 0) dir)
  set fHatHi := numFluxSpace a (U (Fin.last m_x)) (momentU vHi ε fHi)
    (spatialFlux (v (Fin.last m_x)) ε (f (Fin.last m_x)) dir) (spatialFlux vHi ε fHi dir)
  set fluxSum : MomentPair :=
    fluxSplitMinus vHi ε fHi dir a +
    fluxSplitMinus (v (Fin.last m_x)) ε (f (Fin.last m_x)) dir a +
    fluxSplitPlus vLo ε fLo dir a +
    fluxSplitPlus (v 0) ε (f 0) dir a
  have h0_ne_last : (0 : Fin (m_x + 1)) ≠ Fin.last m_x := fun h => by
    have := congrArg Fin.val h; simp at this; omega
  set sInt : Finset (Fin (m_x + 1)) := (Finset.univ.erase (Fin.last m_x)).erase 0
  have hsum_split : ∑ q : Fin (m_x + 1), w q • U q =
      (∑ q ∈ sInt, w q • U q) + w 0 • U 0 + w (Fin.last m_x) • U (Fin.last m_x) := by
    have hmem0 : (0 : Fin (m_x + 1)) ∈ Finset.univ.erase (Fin.last m_x) :=
      Finset.mem_erase.mpr ⟨h0_ne_last, Finset.mem_univ 0⟩
    rw [← Finset.add_sum_erase Finset.univ (fun q => w q • U q) (Finset.mem_univ (Fin.last m_x)),
      ← Finset.add_sum_erase (Finset.univ.erase (Fin.last m_x)) (fun q => w q • U q) hmem0]; abel
  have hcoeff : ((d + 1 : ℝ) * cHat * dt) / dx = γ * w (Fin.last m_x) * a⁻¹ := by
    dsimp only [γ]; field_simp [ne_of_gt hw_last_pos, ne_of_gt hdx, ne_of_gt ha_pos]
  have hdecomp :
      gammaSpace d m_x cHat dt dx U fHatLo fHatHi =
        (∑ q ∈ sInt, w q • U q) + ((1 - γ) * w 0) • U 0 +
        ((1 - γ) * w (Fin.last m_x)) • U (Fin.last m_x) + (γ * w (Fin.last m_x)) • fluxSum := by
    rw [gammaSpace_def]; dsimp only; rw [hsum_split, hcoeff, hw_sym]
    have hpair := space_endpoint_splitting (w := w (Fin.last m_x)) (γ := γ) (ne_of_gt ha_pos)
      (U 0) (U (Fin.last m_x)) (momentU vLo ε fLo) (momentU vHi ε fHi)
      (spatialFlux (v 0) ε (f 0) dir) (spatialFlux (v (Fin.last m_x)) ε (f (Fin.last m_x)) dir)
      (spatialFlux vLo ε fLo dir) (spatialFlux vHi ε fHi dir)
    have hfs : (1 / 2 : ℝ) • (momentU vHi ε fHi - a⁻¹ • spatialFlux vHi ε fHi dir) +
          (1 / 2 : ℝ) • (U (Fin.last m_x) -
            a⁻¹ • spatialFlux (v (Fin.last m_x)) ε (f (Fin.last m_x)) dir) +
          (1 / 2 : ℝ) • (momentU vLo ε fLo + a⁻¹ • spatialFlux vLo ε fLo dir) +
          (1 / 2 : ℝ) • (U 0 + a⁻¹ • spatialFlux (v 0) ε (f 0) dir) = fluxSum := by
      simp only [fluxSum, U, fluxSplitMinus_def, fluxSplitPlus_def]
    rw [hfs] at hpair
    set fterm := (γ * w (Fin.last m_x) * a⁻¹) • (fHatHi - fHatLo)
    calc (∑ q ∈ sInt, w q • U q) + w (Fin.last m_x) • U 0 +
            w (Fin.last m_x) • U (Fin.last m_x) - fterm
        = (∑ q ∈ sInt, w q • U q) +
          (w (Fin.last m_x) • U 0 + w (Fin.last m_x) • U (Fin.last m_x) - fterm) := by abel
      _ = _ := by rw [hpair]; abel
  rw [hdecomp]
  have hU_re := fun q => prop_momentBoundsEulerian (hv q) hε (hf q)
  have hint_cl := closureRealizable_sum_eulerian sInt w U
    (fun q _ => (hw_pos q).le) (fun q _ => (hU_re q).2) (fun q _ => (hU_re q).1.toClosure)
  have ha_ip : 0 < a⁻¹ := inv_pos.mpr ha_pos
  have ha_il : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  have hfp1 := lemma_realizableflux_minus dir hvHi hε hfHi ha_ip ha_il
  have hfp2 := lemma_realizableflux_minus dir (hv (Fin.last m_x)) hε
    (hf (Fin.last m_x)) ha_ip ha_il
  have hfp3 := lemma_realizableflux_plus dir hvLo hε hfLo ha_ip ha_il
  have hfp4 := lemma_realizableflux_plus dir (hv 0) hε (hf 0) ha_ip ha_il
  have hf12 := realizable_add_eulerian hfp1.2 hfp2.2 hfp1.1 hfp2.1
  have hf123 := realizable_add_eulerian hf12.2 hfp3.2 hf12.1 hfp3.1
  have hflux_re : IsRealizable fluxSum ∧ IsEulerianMoment fluxSum :=
    realizable_add_eulerian hf123.2 hfp4.2 hf123.1 hfp4.1
  have h1mγ : 0 ≤ 1 - γ := sub_nonneg.mpr hcfl
  have ht0_cl := And.intro
    (closureRealizable_smul (hU_re 0).1.toClosure (mul_nonneg h1mγ (hw_pos 0).le))
    (isEulerianMoment_smul (hU_re 0).2 ((1 - γ) * w 0))
  have htl_cl := And.intro
    (closureRealizable_smul (hU_re (Fin.last m_x)).1.toClosure (mul_nonneg h1mγ hw_last_pos.le))
    (isEulerianMoment_smul (hU_re (Fin.last m_x)).2 ((1 - γ) * w (Fin.last m_x)))
  by_cases hγ0 : γ = 0
  · have hpos0 : 0 < (1 - γ) * w 0 := by rw [hγ0, sub_zero, one_mul]; exact hw_pos 0
    have ha1 := realizable_add_closureRealizable_eulerian
      (isEulerianMoment_smul (hU_re 0).2 _) hint_cl.2
      (realizable_smul (hU_re 0).1 hpos0) hint_cl.1
    have ha2 := realizable_add_closureRealizable_eulerian ha1.2 htl_cl.2 ha1.1 htl_cl.1
    have ha3 := realizable_add_closureRealizable_eulerian ha2.2
      (isEulerianMoment_smul hflux_re.2 _) ha2.1
      (closureRealizable_smul hflux_re.1.toClosure (mul_nonneg hγ_nn hw_last_pos.le))
    have hcomm :
        (∑ q ∈ sInt, w q • U q) + ((1 - γ) * w 0) • U 0 +
            ((1 - γ) * w (Fin.last m_x)) • U (Fin.last m_x) + (γ * w (Fin.last m_x)) • fluxSum =
        ((1 - γ) * w 0) • U 0 + (∑ q ∈ sInt, w q • U q) +
          ((1 - γ) * w (Fin.last m_x)) • U (Fin.last m_x) + (γ * w (Fin.last m_x)) • fluxSum := by
      abel
    rwa [hcomm]
  · have hfl_re := And.intro
      (realizable_smul hflux_re.1 (mul_pos (lt_of_le_of_ne hγ_nn (Ne.symm hγ0)) hw_last_pos))
      (isEulerianMoment_smul hflux_re.2 (γ * w (Fin.last m_x)))
    have hcl1 := closureRealizable_add_eulerian hint_cl.2 ht0_cl.2 hint_cl.1 ht0_cl.1
    have hcl2 := closureRealizable_add_eulerian hcl1.2 htl_cl.2 hcl1.1 htl_cl.1
    have hfinal := realizable_add_closureRealizable_eulerian hfl_re.2 hcl2.2 hfl_re.1 hcl2.1
    rwa [add_comm]

/-- Integral form of Lemma 8 linking Eq. (1666) to LGL quadrature for degree-`k` polynomials
(`k ≤ 2 * m_x - 1`). -/
theorem lemma_Gamma_realizable_space_integral {d m_x k : ℕ} (hm : 1 ≤ m_x) (hk : k ≤ 2 * m_x - 1)
    (dir : Fin 3) {xL xH cHat dt a : ℝ} (hx : xL < xH) (hcHat : 0 ≤ cHat) (hdt : 0 ≤ dt)
    (ha : 1 ≤ a) {U : ℝ → MomentPair} (hU : IsPolyMomentPair k U)
    {v : Fin (m_x + 1) → Vec3} {ε : ℝ} (hε : 0 < ε)
    {f : Fin (m_x + 1) → Sphere2 → ℝ}
    (hv : ∀ q, ‖v q‖ < 1) (hf : ∀ q, IsRealizableDist (f q))
    (hUnode : ∀ q, U (lglNode m_x xL xH q) = momentU (v q) ε (f q))
    {vLo vHi : Vec3} (hvLo : ‖vLo‖ < 1) (hvHi : ‖vHi‖ < 1)
    {fLo fHi : Sphere2 → ℝ} (hfLo : IsRealizableDist fLo) (hfHi : IsRealizableDist fHi)
    (hcfl : ((d + 1 : ℝ) * cHat * dt * a) /
      ((Quadrature.gaussLobattoUnitRule m_x).weights (Fin.last m_x) * (xH - xL)) ≤ 1) :
    let fHatLo := numFluxSpace a (momentU vLo ε fLo) (U xL)
      (spatialFlux vLo ε fLo dir) (spatialFlux (v 0) ε (f 0) dir)
    let fHatHi := numFluxSpace a (U xH) (momentU vHi ε fHi)
      (spatialFlux (v (Fin.last m_x)) ε (f (Fin.last m_x)) dir) (spatialFlux vHi ε fHi dir)
    let Γ := (1 / (xH - xL)) • (∫ x in xL..xH, (U x).1, fun μ => ∫ x in xL..xH, (U x).2 μ) -
      (((d + 1 : ℝ) * cHat * dt) / (xH - xL)) • (fHatHi - fHatLo)
    IsRealizable Γ ∧ IsEulerianMoment Γ := by
  dsimp only
  have hx0 : U xL = momentU (v 0) ε (f 0) := by rw [← lglNode_zero m_x xL xH, hUnode 0]
  have hxm : U xH = momentU (v (Fin.last m_x)) ε (f (Fin.last m_x)) := by
    rw [← lglNode_last hm xL xH, hUnode (Fin.last m_x)]
  rw [← gammaSpace_eq_integral hm hk hx hU, hx0, hxm,
    show (fun q => U (lglNode m_x xL xH q)) = fun q => momentU (v q) ε (f q) from funext hUnode]
  exact lemma_Gamma_realizable_space hm dir hcHat hdt (sub_pos.mpr hx) ha hε hv hf
    hvLo hvHi hfLo hfHi hcfl

private lemma energy_endpoint_splitting_lo {lam aEps : ℝ} (ha : aEps ≠ 0)
    (U UTilde0 UTildeL F0 FL : MomentPair) :
    U + lam • numFluxEnergy aEps UTildeL UTilde0 FL F0 =
      (U - (lam * aEps) • UTilde0) +
      ((lam * aEps / 2) • (UTildeL + aEps⁻¹ • FL) +
        (lam * aEps / 2) • (UTilde0 + aEps⁻¹ • F0)) := by
  rw [numFluxEnergy_def]; dsimp only
  have haa : aEps * aEps⁻¹ = 1 := mul_inv_cancel₀ ha
  ext
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    linear_combination -(1 / 2 : ℝ) * lam * (FL.1 + F0.1) * haa
  · rename_i μ
    simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination -(1 / 2 : ℝ) * lam * (FL.2 μ + F0.2 μ) * haa

private lemma energy_endpoint_splitting_hi {lam aEps : ℝ} (ha : aEps ≠ 0)
    (U UTildeM UTildeR FM FR : MomentPair) :
    U - lam • numFluxEnergy aEps UTildeM UTildeR FM FR =
      (U - (lam * aEps) • UTildeM) +
      ((lam * aEps / 2) • (UTildeM - aEps⁻¹ • FM) +
        (lam * aEps / 2) • (UTildeR - aEps⁻¹ • FR)) := by
  rw [numFluxEnergy_def]; dsimp only
  have haa : aEps * aEps⁻¹ = 1 := mul_inv_cancel₀ ha
  ext
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    linear_combination (1 / 2 : ℝ) * lam * (FM.1 + FR.1) * haa
  · rename_i μ
    simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination (1 / 2 : ℝ) * lam * (FM.2 μ + FR.2 μ) * haa

private lemma closure_comb3 {c : ℝ} (hc : 0 ≤ c) {A B C : MomentPair}
    (hA : IsClosureRealizable A ∧ IsEulerianMoment A)
    (hB : IsClosureRealizable B ∧ IsEulerianMoment B)
    (hC : IsClosureRealizable C ∧ IsEulerianMoment C) :
    IsClosureRealizable (A + (c • B + c • C)) ∧ IsEulerianMoment (A + (c • B + c • C)) := by
  have hBC := closureRealizable_add_eulerian (isEulerianMoment_smul hB.2 c)
    (isEulerianMoment_smul hC.2 c)
    (closureRealizable_smul hB.1 hc) (closureRealizable_smul hC.1 hc)
  exact closureRealizable_add_eulerian hA.2 hBC.2 hA.1 hBC.1

/-- **Lemma 9** (`lem:Gamma:realizable_energy`): The 1D energy operator `\Gamma^\varepsilon` is
strictly realizable and Eulerian for `2 ≤ m_ε` (`M_ε ≥ 3`) under
`\gamma_{ij}^\varepsilon ≤ W(1 - \|v\|)`, handling `a^\varepsilon ≥ 0` and `\varepsilon_L ≥ 0`. -/
theorem lemma_Gamma_realizable_energy {d m_ε : ℕ} (hm : 2 ≤ m_ε)
    {cHat dt εL εH aEps : ℝ} (hcHat : 0 ≤ cHat) (hdt : 0 ≤ dt)
    (hεL : 0 ≤ εL) (hε_lt : εL < εH)
    {v : Vec3} (hv : ‖v‖ < 1) {du : Matrix (Fin 4) (Fin 4) ℝ}
    (haEps : ∀ ω : Sphere2, |energyShiftQ v du ω| ≤ aEps)
    {f : Fin (m_ε + 1) → Sphere2 → ℝ} (hf : ∀ q, IsRealizableDist (f q))
    {fLo fHi : Sphere2 → ℝ} (hfLo : IsRealizableDist fLo) (hfHi : IsRealizableDist fHi)
    (hcfl : ((d + 1 : ℝ) * cHat * dt * εH * aEps) /
      ((Quadrature.gaussLobattoUnitRule m_ε).weights (Fin.last m_ε) * (εH - εL)) ≤
      lorentzW v * (1 - ‖v‖)) :
    let U := fun q => momentU v (lglNode m_ε εL εH q) (f q)
    let fHatLo := numFluxEnergy aEps (momentUTilde v εL fLo) (momentUTilde v εL (f 0))
      (energyFlux v du εL fLo) (energyFlux v du εL (f 0))
    let fHatHi := numFluxEnergy aEps (momentUTilde v εH (f (Fin.last m_ε)))
      (momentUTilde v εH fHi) (energyFlux v du εH (f (Fin.last m_ε))) (energyFlux v du εH fHi)
    IsRealizable (gammaEnergy d m_ε cHat dt εL εH U fHatLo fHatHi) ∧
      IsEulerianMoment (gammaEnergy d m_ε cHat dt εL εH U fHatLo fHatHi) := by
  dsimp only
  have hm1 : 1 ≤ m_ε := le_trans (by norm_num) hm
  set w := (Quadrature.gaussLobattoUnitRule m_ε).weights
  have hw_pos : ∀ q, 0 < w q := Quadrature.isPositive_gaussLobattoUnitRule hm1
  have hw_sym : w 0 = w (Fin.last m_ε) := gaussLobattoUnitRule_weights_zero_eq_last hm1
  have hw_last_pos : 0 < w (Fin.last m_ε) := hw_pos (Fin.last m_ε)
  have hdε_pos : 0 < εH - εL := sub_pos.mpr hε_lt
  have hεH_pos : 0 < εH := lt_of_le_of_lt hεL hε_lt
  set vol : ℝ := (εH ^ 3 - εL ^ 3) / 3
  have hvol_pos : 0 < vol := by
    dsimp only [vol]
    rw [show εH ^ 3 - εL ^ 3 = (εH - εL) * (εH ^ 2 + εH * εL + εL ^ 2) by ring]
    exact div_pos (mul_pos hdε_pos (by nlinarith)) (by norm_num)
  have haEps_nn : 0 ≤ aEps :=
    le_trans (abs_nonneg _) (haEps ⟨EuclideanSpace.single 0 1, by simp⟩)
  set U := fun q => momentU v (lglNode m_ε εL εH q) (f q)
  set fHatLo := numFluxEnergy aEps (momentUTilde v εL fLo) (momentUTilde v εL (f 0))
    (energyFlux v du εL fLo) (energyFlux v du εL (f 0))
  set fHatHi := numFluxEnergy aEps (momentUTilde v εH (f (Fin.last m_ε)))
    (momentUTilde v εH fHi) (energyFlux v du εH (f (Fin.last m_ε))) (energyFlux v du εH fHi)
  set lamLo : ℝ := ((d + 1 : ℝ) * cHat * dt * εL) / (w (Fin.last m_ε) * (εH - εL))
  set lamHi : ℝ := ((d + 1 : ℝ) * cHat * dt * εH) / (w (Fin.last m_ε) * (εH - εL))
  have hlamLo_nn : 0 ≤ lamLo := div_nonneg (by positivity) (mul_pos hw_last_pos hdε_pos).le
  have hlamHi_nn : 0 ≤ lamHi := div_nonneg (by positivity) (mul_pos hw_last_pos hdε_pos).le
  have hlam_le : lamLo ≤ lamHi := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hε_lt.le (by positivity)) (mul_pos hw_last_pos hdε_pos).le
  have h0_ne_last : (0 : Fin (m_ε + 1)) ≠ Fin.last m_ε := fun h => by
    have := congrArg Fin.val h; simp at this; omega
  set sInt : Finset (Fin (m_ε + 1)) := (Finset.univ.erase (Fin.last m_ε)).erase 0
  have hdecomp :
      gammaEnergy d m_ε cHat dt εL εH U fHatLo fHatHi =
        ((εH - εL) / vol) •
          ((∑ q ∈ sInt, (w q * lglNode m_ε εL εH q ^ 2) • U q) +
            (w 0 * εL ^ 2) • (U 0 + lamLo • fHatLo) +
            (w (Fin.last m_ε) * εH ^ 2) • (U (Fin.last m_ε) - lamHi • fHatHi)) := by
    have hmem0 : (0 : Fin (m_ε + 1)) ∈ Finset.univ.erase (Fin.last m_ε) :=
      Finset.mem_erase.mpr ⟨h0_ne_last, Finset.mem_univ 0⟩
    have hsplit : ∑ q : Fin (m_ε + 1), (w q * lglNode m_ε εL εH q ^ 2) • U q =
        (∑ q ∈ sInt, (w q * lglNode m_ε εL εH q ^ 2) • U q) +
        (w 0 * εL ^ 2) • U 0 + (w (Fin.last m_ε) * εH ^ 2) • U (Fin.last m_ε) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last m_ε)),
        ← Finset.add_sum_erase (Finset.univ.erase (Fin.last m_ε)) _ hmem0,
        lglNode_zero, lglNode_last hm1]; abel
    rw [gammaEnergy_def]; dsimp only [vol]; rw [hsplit]
    have hcLo : ((εH - εL) / vol) * (w 0 * εL ^ 2 * lamLo) =
        (((d + 1 : ℝ) * cHat * dt) / vol) * εL ^ 3 := by
      rw [hw_sym]; dsimp only [lamLo]
      field_simp [ne_of_gt hw_last_pos, ne_of_gt hdε_pos, ne_of_gt hvol_pos]
    have hcHi : ((εH - εL) / vol) * (w (Fin.last m_ε) * εH ^ 2 * lamHi) =
        (((d + 1 : ℝ) * cHat * dt) / vol) * εH ^ 3 := by
      dsimp only [lamHi]; field_simp [ne_of_gt hw_last_pos, ne_of_gt hdε_pos, ne_of_gt hvol_pos]
    simp only [smul_add, smul_sub, smul_smul]; rw [hcLo, hcHi]; abel
  rw [hdecomp]
  have hint_re :
      IsRealizable (∑ q ∈ sInt, (w q * lglNode m_ε εL εH q ^ 2) • U q) ∧
        IsEulerianMoment (∑ q ∈ sInt, (w q * lglNode m_ε εL εH q ^ 2) • U q) := by
    have hq_pos : ∀ q ∈ sInt, 0 < lglNode m_ε εL εH q := fun q hq => by
      have hne0 : q ≠ 0 := (Finset.mem_erase.mp hq).1
      have hnem : q ≠ Fin.last m_ε := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
      exact lt_of_le_of_lt hεL (lglNode_mem_Ioo_interior hm1 hε_lt
        (Nat.pos_of_ne_zero fun h => hne0 (Fin.ext h))
        (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp q.2) fun h => hnem (Fin.ext h))).1
    have hq1_mem : (⟨1, by omega⟩ : Fin (m_ε + 1)) ∈ sInt := by
      simp only [sInt, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff,
        Fin.val_zero, Fin.val_last]; omega
    exact realizable_sum_eulerian sInt (fun q => w q * lglNode m_ε εL εH q ^ 2) U
      (fun q _ => mul_nonneg (hw_pos q).le (sq_nonneg _))
      (fun q hq => (prop_momentBoundsEulerian hv (hq_pos q hq) (hf q)).2)
      (fun q hq => (prop_momentBoundsEulerian hv (hq_pos q hq) (hf q)).1.toClosure)
      ⟨⟨1, by omega⟩, hq1_mem, mul_pos (hw_pos _) (sq_pos_of_pos (hq_pos _ hq1_mem)),
        (prop_momentBoundsEulerian hv (hq_pos _ hq1_mem) (hf _)).1⟩
  have hflux_zero : aEps = 0 → ∀ ε' g, energyFlux v du ε' g = 0 := fun h0 ε' g => by
    have hq0 : ∀ ω : Sphere2, energyShiftQ v du ω = 0 := fun ω => abs_nonpos_iff.mp (h0 ▸ haEps ω)
    ext <;> simp [energyFlux_def, hq0]
  have hbd_hi : ∀ ω : Sphere2, lamHi * aEps ≤ lorentzW v + lagrangianDir v ω 0 := fun ω => by
    have h2 : lamHi * aEps = ((d + 1 : ℝ) * cHat * dt * εH * aEps) /
        (w (Fin.last m_ε) * (εH - εL)) := by dsimp only [lamHi]; ring
    linarith [h2, hcfl, (eulerianEnergy_div_eps_bounds hv ω).1]
  have hLo_cl :
      IsClosureRealizable ((w 0 * εL ^ 2) • (U 0 + lamLo • fHatLo)) ∧
        IsEulerianMoment ((w 0 * εL ^ 2) • (U 0 + lamLo • fHatLo)) := by
    by_cases hεL0 : εL = 0
    · rw [hεL0, zero_pow two_ne_zero, mul_zero, zero_smul]
      exact ⟨isClosureRealizable_zero, isEulerianMoment_zero⟩
    have hεL_pos : 0 < εL := lt_of_le_of_ne hεL (Ne.symm hεL0)
    have hU0 : U 0 = momentU v εL (f 0) := by simp [U, lglNode_zero]
    have hinner : IsClosureRealizable (U 0 + lamLo • fHatLo) ∧
        IsEulerianMoment (U 0 + lamLo • fHatLo) := by
      by_cases ha0 : aEps = 0
      · rw [show fHatLo = 0 by simp [fHatLo, numFluxEnergy_def, ha0, hflux_zero ha0],
          smul_zero, add_zero, hU0]
        exact ⟨(prop_momentBoundsEulerian hv hεL_pos (hf 0)).1.toClosure,
          (prop_momentBoundsEulerian hv hεL_pos (hf 0)).2⟩
      have ha_pos : 0 < aEps := lt_of_le_of_ne haEps_nn (Ne.symm ha0)
      rw [hU0, energy_endpoint_splitting_lo (ne_of_gt ha_pos)]
      exact closure_comb3 (by positivity)
        (lemma_energy_1_closure hv hεL_pos (hf 0) fun ω =>
          (mul_le_mul_of_nonneg_right hlam_le haEps_nn).trans (hbd_hi ω))
        (lemma_energy_2_closure_plus hv hεL_pos hfLo ha_pos haEps)
        (lemma_energy_2_closure_plus hv hεL_pos (hf 0) ha_pos haEps)
    exact ⟨closureRealizable_smul hinner.1 (mul_nonneg (hw_pos 0).le (sq_nonneg _)),
      isEulerianMoment_smul hinner.2 _⟩
  have hHi_cl :
      IsClosureRealizable ((w (Fin.last m_ε) * εH ^ 2) • (U (Fin.last m_ε) - lamHi • fHatHi)) ∧
        IsEulerianMoment ((w (Fin.last m_ε) * εH ^ 2) • (U (Fin.last m_ε) - lamHi • fHatHi)) := by
    have hUm : U (Fin.last m_ε) = momentU v εH (f (Fin.last m_ε)) := by simp [U, lglNode_last hm1]
    have hinner : IsClosureRealizable (U (Fin.last m_ε) - lamHi • fHatHi) ∧
        IsEulerianMoment (U (Fin.last m_ε) - lamHi • fHatHi) := by
      by_cases ha0 : aEps = 0
      · rw [show fHatHi = 0 by simp [fHatHi, numFluxEnergy_def, ha0, hflux_zero ha0],
          smul_zero, sub_zero, hUm]
        exact ⟨(prop_momentBoundsEulerian hv hεH_pos (hf (Fin.last m_ε))).1.toClosure,
          (prop_momentBoundsEulerian hv hεH_pos (hf (Fin.last m_ε))).2⟩
      have ha_pos : 0 < aEps := lt_of_le_of_ne haEps_nn (Ne.symm ha0)
      rw [hUm, energy_endpoint_splitting_hi (ne_of_gt ha_pos)]
      exact closure_comb3 (by positivity)
        (lemma_energy_1_closure hv hεH_pos (hf (Fin.last m_ε)) hbd_hi)
        (lemma_energy_2_closure_minus hv hεH_pos (hf (Fin.last m_ε)) ha_pos haEps)
        (lemma_energy_2_closure_minus hv hεH_pos hfHi ha_pos haEps)
    exact ⟨closureRealizable_smul hinner.1 (mul_nonneg hw_last_pos.le (sq_nonneg _)),
      isEulerianMoment_smul hinner.2 _⟩
  have hsum1 := realizable_add_closureRealizable_eulerian hint_re.2 hLo_cl.2 hint_re.1 hLo_cl.1
  have hsum2 := realizable_add_closureRealizable_eulerian hsum1.2 hHi_cl.2 hsum1.1 hHi_cl.1
  exact ⟨realizable_smul hsum2.1 (div_pos hdε_pos hvol_pos), isEulerianMoment_smul hsum2.2 _⟩

/-- Integral form of Lemma 9 linking Eq. (1657) to LGL quadrature for degree-`k` polynomials
(`k + 2 ≤ 2 * m_ε - 1`). -/
theorem lemma_Gamma_realizable_energy_integral {d m_ε k : ℕ} (hm : 2 ≤ m_ε)
    (hk : k + 2 ≤ 2 * m_ε - 1) {cHat dt εL εH aEps : ℝ} (hcHat : 0 ≤ cHat) (hdt : 0 ≤ dt)
    (hεL : 0 ≤ εL) (hε_lt : εL < εH)
    {U : ℝ → MomentPair} (hU : IsPolyMomentPair k U)
    {v : Vec3} (hv : ‖v‖ < 1) {du : Matrix (Fin 4) (Fin 4) ℝ}
    (haEps : ∀ ω : Sphere2, |energyShiftQ v du ω| ≤ aEps)
    {f : Fin (m_ε + 1) → Sphere2 → ℝ} (hf : ∀ q, IsRealizableDist (f q))
    (hUnode : ∀ q, U (lglNode m_ε εL εH q) = momentU v (lglNode m_ε εL εH q) (f q))
    {fLo fHi : Sphere2 → ℝ} (hfLo : IsRealizableDist fLo) (hfHi : IsRealizableDist fHi)
    (hcfl : ((d + 1 : ℝ) * cHat * dt * εH * aEps) /
      ((Quadrature.gaussLobattoUnitRule m_ε).weights (Fin.last m_ε) * (εH - εL)) ≤
      lorentzW v * (1 - ‖v‖)) :
    let fHatLo := numFluxEnergy aEps (momentUTilde v εL fLo) (momentUTilde v εL (f 0))
      (energyFlux v du εL fLo) (energyFlux v du εL (f 0))
    let fHatHi := numFluxEnergy aEps (momentUTilde v εH (f (Fin.last m_ε)))
      (momentUTilde v εH fHi) (energyFlux v du εH (f (Fin.last m_ε))) (energyFlux v du εH fHi)
    let Γ := (1 / ((εH ^ 3 - εL ^ 3) / 3)) •
        (∫ ε in εL..εH, ε ^ 2 * (U ε).1, fun μ => ∫ ε in εL..εH, ε ^ 2 * (U ε).2 μ) -
      (((d + 1 : ℝ) * cHat * dt) / ((εH ^ 3 - εL ^ 3) / 3)) •
        (εH ^ 3 • fHatHi - εL ^ 3 • fHatLo)
    IsRealizable Γ ∧ IsEulerianMoment Γ := by
  dsimp only
  rw [← gammaEnergy_eq_integral (le_trans (by norm_num) hm) hk hε_lt hU,
    show (fun q => U (lglNode m_ε εL εH q)) = fun q => momentU v (lglNode m_ε εL εH q) (f q) from
      funext hUnode]
  exact lemma_Gamma_realizable_energy hm hcHat hdt hεL hε_lt hv haEps hf hfLo hfHi hcfl

/-- **Lemma 10** (`lem:Uij_realizable`): The forward Euler cell-average update `U_K^{(ij)}`
(Eq. 1674) is realizable and Eulerian whenever `\Gamma^\varepsilon` and `\Gamma^\ell` are
realizable and Eulerian at every tensor-product LG quadrature point. -/
theorem lemma_Uij_realizable {d : ℕ} (K : DGElement d) (m_lg : ℕ)
    (Γε : (Fin d → Fin (m_lg + 1)) → MomentPair)
    (Γx : (ℓ : Fin d) → FaceIndex d m_lg ℓ → MomentPair)
    (hΓε : ∀ qx, IsRealizable (Γε qx) ∧ IsEulerianMoment (Γε qx))
    (hΓx : ∀ ℓ q, IsRealizable (Γx ℓ q) ∧ IsEulerianMoment (Γx ℓ q)) :
    IsRealizable (uExplicitStep K m_lg Γε Γx) ∧
      IsEulerianMoment (uExplicitStep K m_lg Γε Γx) := by
  rw [uExplicitStep_def]
  have hEε := realizable_sum_eulerian Finset.univ (tensorWeightSpace d m_lg) Γε
    (fun qx _ => (tensorWeightSpace_pos d m_lg qx).le)
    (fun qx _ => (hΓε qx).2) (fun qx _ => (hΓε qx).1.toClosure)
    ⟨fun _ => 0, Finset.mem_univ _, tensorWeightSpace_pos d m_lg _, (hΓε _).1⟩
  have hEx_each := fun ℓ : Fin d =>
    closureRealizable_sum_eulerian Finset.univ (tensorWeightFace K m_lg ℓ) (Γx ℓ)
      (fun q _ => (tensorWeightFace_pos K m_lg ℓ q).le)
      (fun q _ => (hΓx ℓ q).2) (fun q _ => (hΓx ℓ q).1.toClosure)
  have hEx_sum :
      IsClosureRealizable
          (∑ ℓ : Fin d, ∑ q : FaceIndex d m_lg ℓ, tensorWeightFace K m_lg ℓ q • Γx ℓ q) ∧
        IsEulerianMoment
          (∑ ℓ : Fin d, ∑ q : FaceIndex d m_lg ℓ, tensorWeightFace K m_lg ℓ q • Γx ℓ q) := by
    simpa using closureRealizable_sum_eulerian Finset.univ (fun _ : Fin d => (1 : ℝ))
      (fun ℓ => ∑ q : FaceIndex d m_lg ℓ, tensorWeightFace K m_lg ℓ q • Γx ℓ q)
      (fun _ _ => zero_le_one) (fun ℓ _ => (hEx_each ℓ).2) (fun ℓ _ => (hEx_each ℓ).1)
  have hsum := realizable_add_closureRealizable_eulerian hEε.2 hEx_sum.2 hEε.1 hEx_sum.1
  exact ⟨realizable_smul hsum.1 (by positivity), isEulerianMoment_smul hsum.2 _⟩

/-- **Proposition 5** (`prop:explicit_step_realizable`): Under the Shu–Osher explicit CFL
time-step conditions (Eq. 1385) and realizability of all auxiliary quadrature states for stages
`j ≤ i`, the explicit update cell average `U_{\mathrm{Ex}}^{(i)}` is strictly realizable and
Eulerian. -/
theorem prop_explicit_step_realizable {s d m_x m_ε m_lg : ℕ}
    (S : ShuOsherIMEX s) (hS_pos : 0 < S.maxCHat) (K : DGElement d)
    (hm_x : 1 ≤ m_x) (hm_ε : 2 ≤ m_ε) (i : Fin s) (dir : Fin d → Fin 3)
    {dt : ℝ} (hdt : 0 ≤ dt)
    (vε : Fin s → (Fin d → Fin (m_lg + 1)) → Vec3)
    (duε : Fin s → (Fin d → Fin (m_lg + 1)) → Matrix (Fin 4) (Fin 4) ℝ)
    (aEps : Fin s → (Fin d → Fin (m_lg + 1)) → ℝ)
    (fε : Fin s → (Fin d → Fin (m_lg + 1)) → Fin (m_ε + 1) → Sphere2 → ℝ)
    (fεLo fεHi : Fin s → (Fin d → Fin (m_lg + 1)) → Sphere2 → ℝ)
    (hvε : ∀ j ≤ i, ∀ qx, ‖vε j qx‖ < 1)
    (haEps : ∀ j ≤ i, ∀ qx ω, |energyShiftQ (vε j qx) (duε j qx) ω| ≤ aEps j qx)
    (hfε : ∀ j ≤ i, ∀ qx q, IsRealizableDist (fε j qx q))
    (hfεLo : ∀ j ≤ i, ∀ qx, IsRealizableDist (fεLo j qx))
    (hfεHi : ∀ j ≤ i, ∀ qx, IsRealizableDist (fεHi j qx))
    (aSpace : Fin s → Fin d → ℝ)
    (vx : Fin s → (ℓ : Fin d) → FaceIndex d m_lg ℓ → Fin (m_x + 1) → Vec3)
    (fx : Fin s → (ℓ : Fin d) → FaceIndex d m_lg ℓ → Fin (m_x + 1) → Sphere2 → ℝ)
    (vxLo vxHi : Fin s → (ℓ : Fin d) → FaceIndex d m_lg ℓ → Vec3)
    (fxLo fxHi : Fin s → (ℓ : Fin d) → FaceIndex d m_lg ℓ → Sphere2 → ℝ)
    (haSpace : ∀ j ≤ i, ∀ ℓ, 1 ≤ aSpace j ℓ)
    (hvx : ∀ j ≤ i, ∀ ℓ q qx, ‖vx j ℓ q qx‖ < 1)
    (hfx : ∀ j ≤ i, ∀ ℓ q qx, IsRealizableDist (fx j ℓ q qx))
    (hvxLo : ∀ j ≤ i, ∀ ℓ q, ‖vxLo j ℓ q‖ < 1)
    (hvxHi : ∀ j ≤ i, ∀ ℓ q, ‖vxHi j ℓ q‖ < 1)
    (hfxLo : ∀ j ≤ i, ∀ ℓ q, IsRealizableDist (fxLo j ℓ q))
    (hfxHi : ∀ j ≤ i, ∀ ℓ q, IsRealizableDist (fxHi j ℓ q))
    (hcfl_ε : ∀ j ≤ i, ∀ qx,
      (d + 1 : ℝ) * dt * K.εH * aEps j qx ≤
        S.cHatMin * lorentzW (vε j qx) * (1 - ‖vε j qx‖) *
          (Quadrature.gaussLobattoUnitRule m_ε).weights (Fin.last m_ε) * K.dEps)
    (hcfl_x : ∀ j ≤ i, ∀ ℓ,
      dt ≤ S.cHatMin *
        ((Quadrature.gaussLobattoUnitRule m_x).weights (Fin.last m_x) * K.dx ℓ /
          ((d + 1 : ℝ) * aSpace j ℓ))) :
    let U_ij : Fin s → MomentPair := fun j =>
      uExplicitStep K m_lg
        (fun qx =>
          gammaEnergy d m_ε (S.cHat i j) dt K.εL K.εH
            (fun q => momentU (vε j qx) (lglNode m_ε K.εL K.εH q) (fε j qx q))
            (numFluxEnergy (aEps j qx) (momentUTilde (vε j qx) K.εL (fεLo j qx))
              (momentUTilde (vε j qx) K.εL (fε j qx 0))
              (energyFlux (vε j qx) (duε j qx) K.εL (fεLo j qx))
              (energyFlux (vε j qx) (duε j qx) K.εL (fε j qx 0)))
            (numFluxEnergy (aEps j qx) (momentUTilde (vε j qx) K.εH (fε j qx (Fin.last m_ε)))
              (momentUTilde (vε j qx) K.εH (fεHi j qx))
              (energyFlux (vε j qx) (duε j qx) K.εH (fε j qx (Fin.last m_ε)))
              (energyFlux (vε j qx) (duε j qx) K.εH (fεHi j qx))))
        (fun ℓ q =>
          let εq := lgNode m_lg K.εL K.εH q.1
          gammaSpace d m_x (S.cHat i j) dt (K.dx ℓ)
            (fun qx => momentU (vx j ℓ q qx) εq (fx j ℓ q qx))
            (numFluxSpace (aSpace j ℓ) (momentU (vxLo j ℓ q) εq (fxLo j ℓ q))
              (momentU (vx j ℓ q 0) εq (fx j ℓ q 0))
              (spatialFlux (vxLo j ℓ q) εq (fxLo j ℓ q) (dir ℓ))
              (spatialFlux (vx j ℓ q 0) εq (fx j ℓ q 0) (dir ℓ)))
            (numFluxSpace (aSpace j ℓ)
              (momentU (vx j ℓ q (Fin.last m_x)) εq (fx j ℓ q (Fin.last m_x)))
              (momentU (vxHi j ℓ q) εq (fxHi j ℓ q))
              (spatialFlux (vx j ℓ q (Fin.last m_x)) εq (fx j ℓ q (Fin.last m_x)) (dir ℓ))
              (spatialFlux (vxHi j ℓ q) εq (fxHi j ℓ q) (dir ℓ))))
    IsRealizable (uStageExplicit S i U_ij) ∧ IsEulerianMoment (uStageExplicit S i U_ij) := by
  intro U_ij
  have hwε_pos : 0 < (Quadrature.gaussLobattoUnitRule m_ε).weights (Fin.last m_ε) :=
    Quadrature.isPositive_gaussLobattoUnitRule (le_trans (by norm_num) hm_ε) (Fin.last m_ε)
  have hwx_pos : 0 < (Quadrature.gaussLobattoUnitRule m_x).weights (Fin.last m_x) :=
    Quadrature.isPositive_gaussLobattoUnitRule hm_x (Fin.last m_x)
  have hUij : ∀ j ≤ i, IsRealizable (U_ij j) ∧ IsEulerianMoment (U_ij j) := fun j hj => by
    refine lemma_Uij_realizable K m_lg _ _ (fun qx => ?_) (fun ℓ q => ?_)
    · refine lemma_Gamma_realizable_energy hm_ε (S.cHat_nonneg i j) hdt K.hεL_nonneg K.hε_lt
        (hvε j hj qx) (haEps j hj qx) (hfε j hj qx) (hfεLo j hj qx) (hfεHi j hj qx) ?_
      rw [div_le_iff₀ (mul_pos hwε_pos (sub_pos.mpr K.hε_lt))]
      have hW_nn : 0 ≤ lorentzW (vε j qx) * (1 - ‖vε j qx‖) *
          (Quadrature.gaussLobattoUnitRule m_ε).weights (Fin.last m_ε) * K.dEps :=
        mul_nonneg (mul_nonneg (mul_nonneg (lorentzW_pos (hvε j hj qx)).le
          (by linarith [hvε j hj qx])) hwε_pos.le) K.dEps_pos.le
      calc (d + 1 : ℝ) * S.cHat i j * dt * K.εH * aEps j qx
          = S.cHat i j * ((d + 1 : ℝ) * dt * K.εH * aEps j qx) := by ring
        _ ≤ S.cHat i j * (S.cHatMin * lorentzW (vε j qx) * (1 - ‖vε j qx‖) *
              (Quadrature.gaussLobattoUnitRule m_ε).weights (Fin.last m_ε) * K.dEps) :=
            mul_le_mul_of_nonneg_left (hcfl_ε j hj qx) (S.cHat_nonneg i j)
        _ = (S.cHatMin * S.cHat i j) * (lorentzW (vε j qx) * (1 - ‖vε j qx‖) *
              (Quadrature.gaussLobattoUnitRule m_ε).weights (Fin.last m_ε) * K.dEps) := by ring
        _ ≤ 1 * (lorentzW (vε j qx) * (1 - ‖vε j qx‖) *
              (Quadrature.gaussLobattoUnitRule m_ε).weights (Fin.last m_ε) * K.dEps) :=
            mul_le_mul_of_nonneg_right (S.cHatMin_mul_cHat_le_one hS_pos i j) hW_nn
        _ = lorentzW (vε j qx) * (1 - ‖vε j qx‖) *
              ((Quadrature.gaussLobattoUnitRule m_ε).weights (Fin.last m_ε) * (K.εH - K.εL)) := by
            rw [DGElement.dEps_def]; ring
    · have hεq_pos : 0 < lgNode m_lg K.εL K.εH q.1 :=
        lt_of_le_of_lt K.hεL_nonneg (lgNode_mem_Ioo m_lg K.hε_lt q.1).1
      refine lemma_Gamma_realizable_space hm_x (dir ℓ) (S.cHat_nonneg i j) hdt (K.dx_pos ℓ)
        (haSpace j hj ℓ) hεq_pos (hvx j hj ℓ q) (hfx j hj ℓ q) (hvxLo j hj ℓ q)
        (hvxHi j hj ℓ q) (hfxLo j hj ℓ q) (hfxHi j hj ℓ q) ?_
      have hden_pos : 0 < (d + 1 : ℝ) * aSpace j ℓ :=
        mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (haSpace j hj ℓ))
      have hwx_dx : 0 < (Quadrature.gaussLobattoUnitRule m_x).weights (Fin.last m_x) * K.dx ℓ :=
        mul_pos hwx_pos (K.dx_pos ℓ)
      rw [div_le_one hwx_dx]
      have hcdt : S.cHat i j * dt ≤
          (Quadrature.gaussLobattoUnitRule m_x).weights (Fin.last m_x) * K.dx ℓ /
            ((d + 1 : ℝ) * aSpace j ℓ) := by
        calc S.cHat i j * dt
            ≤ S.cHat i j * (S.cHatMin *
                ((Quadrature.gaussLobattoUnitRule m_x).weights (Fin.last m_x) * K.dx ℓ /
                  ((d + 1 : ℝ) * aSpace j ℓ))) :=
              mul_le_mul_of_nonneg_left (hcfl_x j hj ℓ) (S.cHat_nonneg i j)
          _ = (S.cHatMin * S.cHat i j) *
                ((Quadrature.gaussLobattoUnitRule m_x).weights (Fin.last m_x) * K.dx ℓ /
                  ((d + 1 : ℝ) * aSpace j ℓ)) := by ring
          _ ≤ 1 * ((Quadrature.gaussLobattoUnitRule m_x).weights (Fin.last m_x) * K.dx ℓ /
                ((d + 1 : ℝ) * aSpace j ℓ)) :=
              mul_le_mul_of_nonneg_right (S.cHatMin_mul_cHat_le_one hS_pos i j)
                (div_nonneg hwx_dx.le hden_pos.le)
          _ = _ := one_mul _
      linarith [(le_div_iff₀ hden_pos).mp hcdt]
  exact lemma_Ui_realizable S i U_ij (fun j hj => (hUij j hj).1) (fun j hj => (hUij j hj).2)

/-- Equivalent explicit `min`-form of the CFL time-step bound (Eq. 1385) when `0 < aEps`. -/
lemma cfl_energy_of_le_min {s d m_ε : ℕ} (S : ShuOsherIMEX s) (K : DGElement d)
    {dt aEps : ℝ} (haEps : 0 < aEps) {v : Vec3} {tSpace : ℝ}
    (hdt : dt ≤ S.cHatMin * min
      (lorentzW v * (1 - ‖v‖) *
        ((Quadrature.gaussLobattoUnitRule m_ε).weights (Fin.last m_ε) * K.dEps /
          ((d + 1 : ℝ) * K.εH * aEps)))
      tSpace)
    (hS : 0 ≤ S.cHatMin) :
    (d + 1 : ℝ) * dt * K.εH * aEps ≤
      S.cHatMin * lorentzW v * (1 - ‖v‖) *
        (Quadrature.gaussLobattoUnitRule m_ε).weights (Fin.last m_ε) * K.dEps := by
  have hεH : 0 < K.εH := lt_of_le_of_lt K.hεL_nonneg K.hε_lt
  have hden : 0 < (d + 1 : ℝ) * K.εH * aEps := by positivity
  have hmul := mul_le_mul_of_nonneg_right
    (hdt.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hS)) hden.le
  have hrhs :
      S.cHatMin * (lorentzW v * (1 - ‖v‖) *
          ((Quadrature.gaussLobattoUnitRule m_ε).weights (Fin.last m_ε) * K.dEps /
            ((d + 1 : ℝ) * K.εH * aEps))) * ((d + 1 : ℝ) * K.εH * aEps) =
      S.cHatMin * lorentzW v * (1 - ‖v‖) *
        (Quadrature.gaussLobattoUnitRule m_ε).weights (Fin.last m_ε) * K.dEps := by
    field_simp [ne_of_gt hden]
  linarith

/-! ### Section 5: Realizability-Enforcing Limiter (Section 4.4) -/

/-- Step 1 limiter parameter `\theta_1` (Eq. 1879), guarding the degenerate case `mMin ≥ m`. -/
def limiterTheta1 (m E_K mMin : ℝ) : ℝ :=
  if mMin < m then min |(m - E_K) / (mMin - E_K)| 1 else 1

lemma limiterTheta1_def :
    limiterTheta1 = fun m E_K mMin =>
      if mMin < m then min |(m - E_K) / (mMin - E_K)| 1 else 1 := by rfl

lemma limiterTheta1_apply (m E_K mMin : ℝ) :
    limiterTheta1 m E_K mMin =
      if mMin < m then min |(m - E_K) / (mMin - E_K)| 1 else 1 := by rfl

lemma limiterTheta1_eq_paper {m E_K mMin : ℝ} (hm : m ≤ E_K) (hlt : mMin < E_K) :
    limiterTheta1 m E_K mMin = min |(m - E_K) / (mMin - E_K)| 1 := by
  rw [limiterTheta1_apply]
  split_ifs with h
  · rfl
  · push Not at h
    have hden : 0 < E_K - mMin := sub_pos.mpr hlt
    have heq : (m - E_K) / (mMin - E_K) = (E_K - m) / (E_K - mMin) := by
      rw [← neg_sub E_K m, ← neg_sub E_K mMin, neg_div_neg_eq]
    have hge : 1 ≤ |(m - E_K) / (mMin - E_K)| := by
      rw [heq, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hm) hden.le), one_le_div hden]; linarith
    exact (min_eq_right hge).symm

lemma limiterTheta1_mem_Icc (m E_K mMin : ℝ) :
    limiterTheta1 m E_K mMin ∈ Set.Icc (0 : ℝ) 1 := by
  rw [limiterTheta1_apply]
  split_ifs
  · exact ⟨le_min (abs_nonneg _) zero_le_one, min_le_right _ _⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- Step 1 of the realizability-enforcing limiter (Eq. 1874). -/
def limitEnergy {Q : Type*} [Fintype Q] [Nonempty Q] (m : ℝ) (U_K : MomentPair)
    (U : Q → MomentPair) (q : Q) : MomentPair :=
  let mMin := Finset.univ.inf' Finset.univ_nonempty (fun p : Q => (U p).1)
  let θ₁ := limiterTheta1 m U_K.1 mMin
  (θ₁ * (U q).1 + (1 - θ₁) * U_K.1, (U q).2)

lemma limitEnergy_def {Q : Type*} [Fintype Q] [Nonempty Q] (m : ℝ) (U_K : MomentPair)
    (U : Q → MomentPair) :
    limitEnergy m U_K U = fun q =>
      let mMin := Finset.univ.inf' Finset.univ_nonempty (fun p : Q => (U p).1)
      let θ₁ := limiterTheta1 m U_K.1 mMin
      (θ₁ * (U q).1 + (1 - θ₁) * U_K.1, (U q).2) := by rfl

lemma limitEnergy_fst_ge {Q : Type*} [Fintype Q] [Nonempty Q] {m : ℝ} {U_K : MomentPair}
    (hm : m ≤ U_K.1) (U : Q → MomentPair) (q : Q) : m ≤ (limitEnergy m U_K U q).1 := by
  rw [limitEnergy_def]; dsimp only
  set mMin := Finset.univ.inf' Finset.univ_nonempty (fun p : Q => (U p).1)
  have hq : mMin ≤ (U q).1 := Finset.inf'_le (fun p : Q => (U p).1) (Finset.mem_univ q)
  have hθ := limiterTheta1_mem_Icc m U_K.1 mMin
  refine le_trans ?_ (show limiterTheta1 m U_K.1 mMin * mMin +
      (1 - limiterTheta1 m U_K.1 mMin) * U_K.1 ≤
      limiterTheta1 m U_K.1 mMin * (U q).1 + (1 - limiterTheta1 m U_K.1 mMin) * U_K.1 by
    nlinarith [hθ.1])
  rw [limiterTheta1_apply]
  split_ifs with hlt
  · have hden : 0 < U_K.1 - mMin := by linarith
    have heq : (m - U_K.1) / (mMin - U_K.1) = (U_K.1 - m) / (U_K.1 - mMin) := by
      rw [← neg_sub U_K.1 m, ← neg_sub U_K.1 mMin, neg_div_neg_eq]
    rw [heq, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hm) hden.le),
      min_eq_left ((div_le_one hden).mpr (by linarith))]
    have hcalc : (U_K.1 - m) / (U_K.1 - mMin) * mMin +
        (1 - (U_K.1 - m) / (U_K.1 - mMin)) * U_K.1 = m := by
      field_simp [ne_of_gt hden]; ring
    linarith
  · push Not at hlt; linarith

lemma limitEnergy_isEulerianMoment {Q : Type*} [Fintype Q] [Nonempty Q] (m : ℝ)
    (U_K : MomentPair) {U : Q → MomentPair} {q : Q} (hE : IsEulerianMoment (U q)) :
    IsEulerianMoment (limitEnergy m U_K U q) := by
  simpa [isEulerianMoment_def, limitEnergy_def] using hE

/-- Parametrized line segment `s_q(ψ) = ψ \overline{U}_q + (1 - ψ) U_K` (Eq. 1897). -/
def limiterLine (U_K U_q : MomentPair) (ψ : ℝ) : MomentPair :=
  ψ • U_q + (1 - ψ) • U_K

lemma limiterLine_def :
    limiterLine = fun U_K U_q ψ => ψ • U_q + (1 - ψ) • U_K := by rfl

@[simp] lemma limiterLine_zero (U_K U_q : MomentPair) : limiterLine U_K U_q 0 = U_K := by
  simp [limiterLine_def]

@[simp] lemma limiterLine_one (U_K U_q : MomentPair) : limiterLine U_K U_q 1 = U_q := by
  simp [limiterLine_def]

private lemma limiterLine_isEulerianMoment {U_K U_q : MomentPair}
    (hEK : IsEulerianMoment U_K) (hEq : IsEulerianMoment U_q) (ψ : ℝ) :
    IsEulerianMoment (limiterLine U_K U_q ψ) :=
  isEulerianMoment_add (isEulerianMoment_smul hEq ψ) (isEulerianMoment_smul hEK (1 - ψ))

private lemma realizabilityGap_of_isEulerianMoment {M : MomentPair} (hE : IsEulerianMoment M) :
    realizabilityGap M = M.1 - ‖spatialPart M.2‖ := by
  rw [realizabilityGap_def]; dsimp only
  rw [minkowskiNormSq_of_isEulerianMoment hE, Real.sqrt_sq (norm_nonneg _)]

private lemma realizabilityGap_limiterLine_concave {U_K U_q : MomentPair}
    (hEK : IsEulerianMoment U_K) (hEq : IsEulerianMoment U_q)
    {ψ₁ ψ₂ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * realizabilityGap (limiterLine U_K U_q ψ₁) +
      t * realizabilityGap (limiterLine U_K U_q ψ₂) ≤
      realizabilityGap (limiterLine U_K U_q ((1 - t) * ψ₁ + t * ψ₂)) := by
  rw [realizabilityGap_of_isEulerianMoment (limiterLine_isEulerianMoment hEK hEq ψ₁),
    realizabilityGap_of_isEulerianMoment (limiterLine_isEulerianMoment hEK hEq ψ₂),
    realizabilityGap_of_isEulerianMoment (limiterLine_isEulerianMoment hEK hEq _)]
  have hcomb : limiterLine U_K U_q ((1 - t) * ψ₁ + t * ψ₂) =
      (1 - t) • limiterLine U_K U_q ψ₁ + t • limiterLine U_K U_q ψ₂ := by
    simp only [limiterLine_def]; module
  rw [hcomb, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, smul_eq_mul, smul_eq_mul,
    Prod.snd_add, Prod.smul_snd, Prod.smul_snd, spatialPart_add, spatialPart_smul,
    spatialPart_smul]
  have htri :
      ‖(1 - t) • spatialPart (limiterLine U_K U_q ψ₁).2 +
          t • spatialPart (limiterLine U_K U_q ψ₂).2‖ ≤
        (1 - t) * ‖spatialPart (limiterLine U_K U_q ψ₁).2‖ +
          t * ‖spatialPart (limiterLine U_K U_q ψ₂).2‖ :=
    (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0])
  linarith

private lemma boundary_psi_not_lt {U_K U_q : MomentPair}
    (hEK : IsEulerianMoment U_K) (hEq : IsEulerianMoment U_q)
    (hK_gap : 0 < realizabilityGap U_K) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hga : realizabilityGap (limiterLine U_K U_q a) = 0)
    (hgb : realizabilityGap (limiterLine U_K U_q b) = 0) : False := by
  have hb : 0 < b := lt_trans ha hab
  have hconc := realizabilityGap_limiterLine_concave hEK hEq (ψ₁ := 0) (ψ₂ := b)
    (div_nonneg ha.le hb.le) ((div_le_one hb).mpr hab.le)
  have heq : (1 - a / b) * 0 + (a / b) * b = a := by field_simp [ne_of_gt hb]; ring
  rw [heq, limiterLine_zero, hga, hgb, mul_zero, add_zero] at hconc
  linarith [mul_pos (sub_pos.mpr ((div_lt_one hb).mpr hab)) hK_gap]

/-- Unique boundary intersection of `s_q(ψ)` with `\partial\mathcal{R}` (Section 4.4). -/
theorem existsUnique_boundary_psi {U_K U_q : MomentPair}
    (hEK : IsEulerianMoment U_K) (hEq : IsEulerianMoment U_q)
    (hK_gap : 0 < realizabilityGap U_K) (hq_gap : realizabilityGap U_q < 0) :
    ∃! ψ : ℝ, ψ ∈ Set.Ioo (0 : ℝ) 1 ∧ realizabilityGap (limiterLine U_K U_q ψ) = 0 := by
  let g : ℝ → ℝ := fun ψ => realizabilityGap (limiterLine U_K U_q ψ)
  have hg_cont : Continuous g := by
    have hfun : g = fun ψ => (ψ * U_q.1 + (1 - ψ) * U_K.1) -
        ‖ψ • spatialPart U_q.2 + (1 - ψ) • spatialPart U_K.2‖ := funext fun ψ => by
      dsimp only [g]
      rw [realizabilityGap_of_isEulerianMoment (limiterLine_isEulerianMoment hEK hEq ψ)]
      simp [limiterLine_def]
    rw [hfun]
    exact ((continuous_id.mul continuous_const).add
      ((continuous_const.sub continuous_id).mul continuous_const)).sub
      (((continuous_id.smul continuous_const).add
        ((continuous_const.sub continuous_id).smul continuous_const)).norm)
  have hg0 : 0 < g 0 := by simpa [g] using hK_gap
  have hg1 : g 1 < 0 := by simpa [g] using hq_gap
  obtain ⟨ψ, hψ_mem, hψ_zero⟩ :=
    intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hg_cont.continuousOn ⟨hg1.le, hg0.le⟩
  have hψ_pos : 0 < ψ := lt_of_le_of_ne hψ_mem.1 fun h => by rw [← h] at hψ_zero; linarith
  have hψ_lt : ψ < 1 := lt_of_le_of_ne hψ_mem.2 fun h => by rw [h] at hψ_zero; linarith
  refine ⟨ψ, ⟨⟨hψ_pos, hψ_lt⟩, hψ_zero⟩, fun ψ' ⟨⟨hψ'_pos, _⟩, hψ'_zero⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact boundary_psi_not_lt hEK hEq hK_gap hψ'_pos hlt hψ'_zero hψ_zero
  · exact boundary_psi_not_lt hEK hEq hK_gap hψ_pos hgt hψ_zero hψ'_zero

/-- Nodal Step 2 parameter `\psi_q \in [0, 1]`. -/
def limiterPsi (U_K U_q : MomentPair) : ℝ :=
  if hq : realizabilityGap U_q < 0 then
    @dite _ (IsEulerianMoment U_K ∧ IsEulerianMoment U_q ∧ 0 < realizabilityGap U_K)
      (Classical.propDecidable _)
      (fun h => (existsUnique_boundary_psi h.1 h.2.1 h.2.2 hq).choose)
      (fun _ => 0)
  else 1

lemma limiterPsi_mem_Icc (U_K U_q : MomentPair) : limiterPsi U_K U_q ∈ Set.Icc (0 : ℝ) 1 := by
  rw [limiterPsi]
  split_ifs with hq h
  · have hspec := (existsUnique_boundary_psi h.1 h.2.1 h.2.2 hq).choose_spec.1.1
    exact ⟨hspec.1.le, hspec.2.le⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩

lemma realizabilityGap_limiterLine_limiterPsi_nonneg {U_K U_q : MomentPair}
    (hK : 0 ≤ realizabilityGap U_K) :
    0 ≤ realizabilityGap (limiterLine U_K U_q (limiterPsi U_K U_q)) := by
  rw [limiterPsi]
  split_ifs with hq h
  · linarith [(existsUnique_boundary_psi h.1 h.2.1 h.2.2 hq).choose_spec.1.2]
  · simpa using hK
  · push Not at hq; simpa using hq

/-- Step 2 limiter parameter `\theta_2 = \min_{q \in Q} \psi_q` (Eq. 1907). -/
def limiterTheta2 {Q : Type*} [Fintype Q] [Nonempty Q] (U_K : MomentPair)
    (U_bar : Q → MomentPair) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun q : Q => limiterPsi U_K (U_bar q))

lemma limiterTheta2_def {Q : Type*} [Fintype Q] [Nonempty Q] (U_K : MomentPair)
    (U_bar : Q → MomentPair) :
    limiterTheta2 U_K U_bar =
      Finset.univ.inf' Finset.univ_nonempty (fun q : Q => limiterPsi U_K (U_bar q)) := by rfl

lemma limiterTheta2_mem_Icc {Q : Type*} [Fintype Q] [Nonempty Q] (U_K : MomentPair)
    (U_bar : Q → MomentPair) : limiterTheta2 U_K U_bar ∈ Set.Icc (0 : ℝ) 1 := by
  rw [limiterTheta2_def]
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  exact ⟨Finset.le_inf' _ _ fun q _ => (limiterPsi_mem_Icc U_K (U_bar q)).1,
    (Finset.inf'_le (fun q : Q => limiterPsi U_K (U_bar q)) (Finset.mem_univ q₀)).trans
      (limiterPsi_mem_Icc U_K (U_bar q₀)).2⟩

/-- Full two-step realizability-enforcing limiter `\overline{\overline{U}}_h` (Eqs. 1874–1906). -/
def limitMoments {Q : Type*} [Fintype Q] [Nonempty Q] (m : ℝ) (U_K : MomentPair)
    (U : Q → MomentPair) (q : Q) : MomentPair :=
  let U_bar := limitEnergy m U_K U
  limiterLine U_K (U_bar q) (limiterTheta2 U_K U_bar)

lemma limitMoments_def {Q : Type*} [Fintype Q] [Nonempty Q] (m : ℝ) (U_K : MomentPair)
    (U : Q → MomentPair) :
    limitMoments m U_K U = fun q =>
      let U_bar := limitEnergy m U_K U
      limiterLine U_K (U_bar q) (limiterTheta2 U_K U_bar) := by rfl

/-- Exact cell-average conservation by the two-step realizability-enforcing limiter (Eq. 1908). -/
theorem limitMoments_preserves_cellAvg {Q : Type*} [Fintype Q] [Nonempty Q]
    (m : ℝ) (U_K : MomentPair) (U : Q → MomentPair) (w : Q → ℝ)
    (hw : ∑ q : Q, w q = 1) (havg : ∑ q : Q, w q • U q = U_K) :
    ∑ q : Q, w q • limitMoments m U_K U q = U_K := by
  have hstep1 : ∑ q : Q, w q • limitEnergy m U_K U q = U_K := by
    set mMin := Finset.univ.inf' Finset.univ_nonempty (fun p : Q => (U p).1)
    set θ₁ := limiterTheta1 m U_K.1 mMin
    have hfst : ∑ q : Q, w q * (U q).1 = U_K.1 := by
      simpa [Prod.fst_sum] using congrArg Prod.fst havg
    have hsnd : ∑ q : Q, w q • (U q).2 = U_K.2 := by
      simpa [Prod.snd_sum] using congrArg Prod.snd havg
    ext
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, limitEnergy_def]
      calc ∑ q : Q, w q * (θ₁ * (U q).1 + (1 - θ₁) * U_K.1)
          = θ₁ * (∑ q : Q, w q * (U q).1) + (1 - θ₁) * (∑ q : Q, w q) * U_K.1 := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (w _) θ₁, mul_assoc,
              ← Finset.mul_sum, ← Finset.sum_mul]; ring
        _ = U_K.1 := by rw [hfst, hw]; ring
    · rename_i μ; simpa [Prod.snd_sum, Finset.sum_apply, limitEnergy_def] using congrFun hsnd μ
  rw [limitMoments_def]
  set U_bar := limitEnergy m U_K U
  set θ₂ := limiterTheta2 U_K U_bar
  calc ∑ q : Q, w q • limiterLine U_K (U_bar q) θ₂
      = ∑ q : Q, (θ₂ • (w q • U_bar q) + ((1 - θ₂) * w q) • U_K) :=
        Finset.sum_congr rfl fun q _ => by
          rw [limiterLine_def, smul_add, smul_smul, smul_smul, mul_comm (w q) θ₂,
            mul_comm (w q) (1 - θ₂), ← smul_smul]
    _ = θ₂ • (∑ q : Q, w q • U_bar q) + ((1 - θ₂) * ∑ q : Q, w q) • U_K := by
        rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul, ← Finset.mul_sum]
    _ = U_K := by rw [hstep1, hw, mul_one, ← add_smul]; norm_num

private lemma realizabilityGap_limitMoments_nonneg {Q : Type*} [Fintype Q] [Nonempty Q]
    {m : ℝ} {U_K : MomentPair} {U : Q → MomentPair}
    (hK_re : IsRealizable U_K) (hK_eu : IsEulerianMoment U_K)
    (hU_eu : ∀ q, IsEulerianMoment (U q)) (q : Q) :
    0 ≤ realizabilityGap (limitMoments m U_K U q) := by
  rw [limitMoments_def]; dsimp only
  set U_bar := limitEnergy m U_K U
  set θ₂ := limiterTheta2 U_K U_bar
  set ψq := limiterPsi U_K (U_bar q)
  have hθ₂_mem := limiterTheta2_mem_Icc U_K U_bar
  have hθ₂_le : θ₂ ≤ ψq :=
    Finset.inf'_le (fun p : Q => limiterPsi U_K (U_bar p)) (Finset.mem_univ q)
  have hK_gap : 0 ≤ realizabilityGap U_K := (isRealizable_iff_gap.mp hK_re).2.2
  have hEq : IsEulerianMoment (U_bar q) := limitEnergy_isEulerianMoment m U_K (hU_eu q)
  have hψq_gap : 0 ≤ realizabilityGap (limiterLine U_K (U_bar q) ψq) :=
    realizabilityGap_limiterLine_limiterPsi_nonneg hK_gap
  by_cases hψ0 : ψq = 0
  · have hθ0 : θ₂ = 0 := le_antisymm (hψ0 ▸ hθ₂_le) hθ₂_mem.1
    rw [hθ0, limiterLine_zero]; exact hK_gap
  · have hψ_pos : 0 < ψq := lt_of_le_of_ne (limiterPsi_mem_Icc U_K (U_bar q)).1 (Ne.symm hψ0)
    have ht0 : 0 ≤ θ₂ / ψq := div_nonneg hθ₂_mem.1 hψ_pos.le
    have ht1 : θ₂ / ψq ≤ 1 := (div_le_one hψ_pos).mpr hθ₂_le
    have hconc := realizabilityGap_limiterLine_concave hK_eu hEq (ψ₁ := 0) (ψ₂ := ψq) ht0 ht1
    have heq : (1 - θ₂ / ψq) * 0 + (θ₂ / ψq) * ψq = θ₂ := by field_simp [ne_of_gt hψ_pos]; ring
    rw [heq, limiterLine_zero] at hconc
    exact (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hK_gap)
      (mul_nonneg ht0 hψq_gap)).trans hconc

/-- Pointwise realizability of the two-step limiter for any positive energy floor `0 < m ≤ U_K.1`
(Section 4.4). -/
theorem limitMoments_realizable {Q : Type*} [Fintype Q] [Nonempty Q]
    {m : ℝ} {U_K : MomentPair} {U : Q → MomentPair}
    (hm_pos : 0 < m) (hm_le : m ≤ U_K.1)
    (hK_re : IsRealizable U_K) (hK_eu : IsEulerianMoment U_K)
    (hU_eu : ∀ q, IsEulerianMoment (U q)) (q : Q) :
    IsRealizable (limitMoments m U_K U q) ∧ IsEulerianMoment (limitMoments m U_K U q) := by
  have hE : IsEulerianMoment (limitMoments m U_K U q) := by
    rw [limitMoments_def]
    exact limiterLine_isEulerianMoment hK_eu (limitEnergy_isEulerianMoment m U_K (hU_eu q)) _
  have hgap := realizabilityGap_limitMoments_nonneg (m := m) hK_re hK_eu hU_eu q
  have hθ₂ := limiterTheta2_mem_Icc U_K (limitEnergy m U_K U)
  have hbar := limitEnergy_fst_ge hm_le U q
  have hfst : 0 < (limitMoments m U_K U q).1 := by
    rw [limitMoments_def, limiterLine_def]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    nlinarith [hθ₂.1, hθ₂.2]
  refine ⟨isRealizable_iff_gap.mpr ⟨hfst, ?_, hgap⟩, hE⟩
  rw [minkowskiNormSq_of_isEulerianMoment hE]; exact sq_nonneg _

/-- Pointwise realizability of the two-step limiter with zero floor `m = 0` (Eq. 1883) whenever
Step 1 produces no degenerate `(0, 0)` node. -/
theorem limitMoments_realizable_zeroFloor {Q : Type*} [Fintype Q] [Nonempty Q]
    {U_K : MomentPair} {U : Q → MomentPair}
    (hK_re : IsRealizable U_K) (hK_eu : IsEulerianMoment U_K)
    (hU_eu : ∀ q, IsEulerianMoment (U q))
    (hne0 : ∀ q, limitEnergy 0 U_K U q ≠ 0) (q : Q) :
    IsRealizable (limitMoments 0 U_K U q) ∧ IsEulerianMoment (limitMoments 0 U_K U q) := by
  have hE : IsEulerianMoment (limitMoments 0 U_K U q) := by
    rw [limitMoments_def]
    exact limiterLine_isEulerianMoment hK_eu (limitEnergy_isEulerianMoment 0 U_K (hU_eu q)) _
  have hgap := realizabilityGap_limitMoments_nonneg (m := 0) hK_re hK_eu hU_eu q
  have hθ₂ := limiterTheta2_mem_Icc U_K (limitEnergy 0 U_K U)
  have hK1 : 0 < U_K.1 := (isRealizable_iff_gap.mp hK_re).1
  have hbar := limitEnergy_fst_ge (le_of_lt hK1) U q
  have hfst : 0 < (limitMoments 0 U_K U q).1 := by
    rw [limitMoments_def, limiterLine_def]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    by_cases h1 : limiterTheta2 U_K (limitEnergy 0 U_K U) = 1
    · rw [h1, one_mul, sub_self, zero_mul, add_zero]
      by_contra hle; push Not at hle
      have h0 : (limitEnergy 0 U_K U q).1 = 0 := le_antisymm hle hbar
      have hgap_q : 0 ≤ realizabilityGap (limitEnergy 0 U_K U q) := by
        simpa [limitMoments_def, h1] using hgap
      have hEq := limitEnergy_isEulerianMoment 0 U_K (hU_eu q)
      rw [realizabilityGap_of_isEulerianMoment hEq, h0, zero_sub, neg_nonneg] at hgap_q
      have hsp0 : spatialPart (limitEnergy 0 U_K U q).2 = 0 :=
        norm_eq_zero.mp (le_antisymm hgap_q (norm_nonneg _))
      have hEq0 : (limitEnergy 0 U_K U q).2 0 = 0 := by rwa [isEulerianMoment_def] at hEq
      have hvec0 : (limitEnergy 0 U_K U q).2 = 0 := by
        rw [← mkVec4_spatialPart (limitEnergy 0 U_K U q).2, hEq0, hsp0]
        ext μ; refine Fin.cases (by simp) (fun i => by simp) μ
      exact hne0 q (Prod.ext h0 hvec0)
    · have h1m : 0 < 1 - limiterTheta2 U_K (limitEnergy 0 U_K U) :=
        sub_pos.mpr (lt_of_le_of_ne hθ₂.2 h1)
      nlinarith [hθ₂.1, hbar]
  refine ⟨isRealizable_iff_gap.mpr ⟨hfst, ?_, hgap⟩, hE⟩
  rw [minkowskiNormSq_of_isEulerianMoment hE]; exact sq_nonneg _

end
end

end Papers.arxiv_2501_06388
