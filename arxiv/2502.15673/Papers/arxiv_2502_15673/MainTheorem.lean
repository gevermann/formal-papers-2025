module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Blanc, Alice Contat, "Blow-up
   rate of solution to generalised Blasius equation", arXiv:2502.15673,
   https://arxiv.org/abs/2502.15673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2502_15673.Permanence
public import Papers.arxiv_2502_15673.Reduction

/-!
# Blow-Up Rate of Solutions to the Generalised Blasius Equation (`arxiv-2502.15673`)

Completes Section 3 (`\label{prop:climax}`, lines 494–503, and lines 507–555) and proves the
unconditional main theorem (`\label{thm:main}`, lines 91–106) of Guillaume Blanc and Alice Contat,
*Blow-up rate of solution to generalised Blasius equation*
(`blasiusVbis.tex`):

1. **Proposition `prop:climax`**: for every dimension $d \ge 1$ and every maximal Blasius
   solution $(T, y)$, the time-changed Lotka–Volterra trajectory `ODE.blasiusW d T y` is a global
   forward solution of `ODE.lvField d` in `ODE.lvPosOrthant d`. Hence:
   - for $1 \le d \le 10$, $w(t) \to w^* = (1/(d+1), \dots, d/(d+1))$ as $t \to \infty$;
   - for all $d \ge 1$, $w$ is permanent
     ($\exists c > 0,\ \forall t \ge 0,\ \forall i,\, w_i(t) \ge c$)
     and Cesàro convergent ($t^{-1} \int_0^t w_i(s)\,\mathrm{d}s \to i/(d+1)$).
2. **Strong blow-up rate (`eq:goalstrong`, $1 \le d \le 10$)**: $v_0(t) \to (d+1)^{-1}$ and for
   every $i \le d$, $y^{(i)}(t) \sim (d + 1) \cdot i! / (T - t)^{i+1}$ as $t \to T^-$.
3. **General blow-up rates (`thm:main` part 2, all $d \ge 1$)**: tight $\Theta((T - t)^{-(i+1)})$
   bounds on $[t_0, T)$ and near $T^-$, mean time-change limit $\psi(t)/t \to (d+1)^{-1}$
   (`eq:meanchi`), and logarithmic integral asymptotics
   $\int_0^t y(s)\,\mathrm{d}s \sim (d + 1)\ln(1 / (T - t))$ (`eq:goal`).
4. **Joint intended-domain witnesses**: explicit $d = 1$ solution `ODE.blasiusSolOne` and $d = 11$
   witness strictly beyond Goh's $d \le 10$ barrier.

## Main declarations

* `ODE.IsMaximalBlasiusSol.tendsto_blasiusW_of_le_ten`,
  `ODE.IsMaximalBlasiusSol.permanence_blasiusW`,
  `ODE.IsMaximalBlasiusSol.cesaro_blasiusW`, `ODE.IsMaximalBlasiusSol.prop_climax`.
* `ODE.IsMaximalBlasiusSol.tendsto_blasiusV0_of_le_ten`,
  `ODE.IsMaximalBlasiusSol.tendsto_mul_pow_iteratedDeriv_of_le_ten`,
  `ODE.IsMaximalBlasiusSol.isEquivalent_iteratedDeriv_of_le_ten`.
* `ODE.IsMaximalBlasiusSol.exists_bounds_iteratedDeriv`,
  `ODE.IsMaximalBlasiusSol.theta_iteratedDeriv`,
  `ODE.IsMaximalBlasiusSol.tendsto_blasiusPsi_div`,
  `ODE.IsMaximalBlasiusSol.tendsto_integral_div_log`,
  `ODE.IsMaximalBlasiusSol.isEquivalent_integral`.
* `ODE.IsMaximalBlasiusSol.main`, `ODE.thm_main`.
* `ODE.thm_main_one_witness`, `ODE.thm_main_d11_witness`, `ODE.isEquivalent_blasiusSolOne`.

## Source correspondence

`blasiusVbis.tex`: `\label{thm:main}` (lines 91–106),
`\label{eq:goalstrong}`, `\label{eq:goal}`, lines 61–62, `\label{prop:climax}` (lines 494–503),
proof on lines 510–555 (`\label{eq:meanchi}`).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Function intervalIntegral MeasureTheory Set ODE
open scoped Asymptotics Interval Nat Topology

namespace Papers.arxiv_2502_15673.ODE

/-! ## 1. Unconditional Proof of `prop:climax` -/
section Climax

/-- **Proposition `prop:climax` (part 1, lines 496–497)**: for `1 ≤ d ≤ 10`, `blasiusW d T y t`
converges to the equilibrium `lvEqPt d` as `t → ∞`. -/
theorem IsMaximalBlasiusSol.tendsto_blasiusW_of_le_ten {d : ℕ} (hd : 1 ≤ d) (hd10 : d ≤ 10)
    {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) :
    Tendsto (blasiusW d T y) atTop (𝓝 (lvEqPt d)) := by
  obtain ⟨hw0, _, hsol⟩ := hy.isGlobalForwardODESol_blasiusW hd
  exact lv_tendsto_eqPt_of_le_ten hd hd10 hw0 hsol

/-- **Proposition `prop:climax` (part 2a, permanence, line 499)**: for every `d ≥ 1` and maximal
Blasius solution `(T, y)`, there exists `c > 0` such that `c ≤ blasiusW d T y t i` for all
`t ≥ 0` and `i : Fin d`. -/
theorem IsMaximalBlasiusSol.permanence_blasiusW {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) :
    ∃ c > (0 : ℝ), ∀ t ∈ Ici 0, ∀ i : Fin d, c ≤ blasiusW d T y t i := by
  obtain ⟨hw0, _, hsol⟩ := hy.isGlobalForwardODESol_blasiusW hd
  exact prop_lessbasic_permanence hd hw0 hsol

/-- **Proposition `prop:climax` (part 2b, Cesàro convergence, lines 500–501)**: for every `d ≥ 1`,
`t⁻¹ * ∫_0^t w_i(s) ds → (i + 1) / (d + 1)` as `t → ∞`. -/
theorem IsMaximalBlasiusSol.cesaro_blasiusW {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) (i : Fin d) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, blasiusW d T y s i) atTop
      (𝓝 ((i.1 + 1 : ℝ) / (d + 1 : ℝ))) := by
  obtain ⟨hw0, _, hsol⟩ := hy.isGlobalForwardODESol_blasiusW hd
  simpa only [lvEqPt_apply] using prop_lessbasic_cesaro_coord hd hw0 hsol i

/-- **Full Proposition `prop:climax` (lines 494–503)**: for every `d ≥ 1` and maximal Blasius
solution `(T, y)`:
- if `d ≤ 10`, each coordinate `w_i(t) → (i + 1) / (d + 1)` as `t → ∞`;
- unconditionally, `w` is permanent and Cesàro convergent to `((i + 1) / (d + 1))`. -/
theorem IsMaximalBlasiusSol.prop_climax {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) :
    (d ≤ 10 → ∀ i : Fin d,
      Tendsto (fun t ↦ blasiusW d T y t i) atTop (𝓝 ((i.1 + 1 : ℝ) / (d + 1 : ℝ)))) ∧
    (∃ c > (0 : ℝ), ∀ t ∈ Ici 0, ∀ i : Fin d, c ≤ blasiusW d T y t i) ∧
    (∀ i : Fin d, Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, blasiusW d T y s i) atTop
      (𝓝 ((i.1 + 1 : ℝ) / (d + 1 : ℝ)))) :=
  ⟨fun hd10 i ↦ by
      simpa only [lvEqPt_apply] using tendsto_pi_nhds.mp (hy.tendsto_blasiusW_of_le_ten hd hd10) i,
    hy.permanence_blasiusW hd, hy.cesaro_blasiusW hd⟩

end Climax

/-! ## 2. Strong Blow-Up Rate (`eq:goalstrong`, `1 ≤ d ≤ 10`) -/
section StrongRate

/-- For `1 ≤ d ≤ 10`, `v₀(t) → 1 / (d + 1)` as `t → ∞` (line 514). -/
theorem IsMaximalBlasiusSol.tendsto_blasiusV0_of_le_ten {d : ℕ} (hd : 1 ≤ d) (hd10 : d ≤ 10)
    {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) :
    Tendsto (blasiusV0 T y) atTop (𝓝 (1 / (d + 1 : ℝ))) := by
  have hw_lim := hy.tendsto_blasiusW_of_le_ten hd hd10
  have hw1_lim : Tendsto (fun u ↦ blasiusW d T y u ⟨0, hd⟩) atTop (𝓝 (1 / (d + 1 : ℝ))) := by
    simpa only [lvEqPt_apply, Fin.val_zero, Nat.cast_zero, zero_add] using
      tendsto_pi_nhds.mp hw_lim ⟨0, hd⟩
  have hv1_lim : Tendsto (fun t ↦ blasiusV d T y t ⟨0, hd⟩) atTop (𝓝 (1 / (d + 1 : ℝ))) := by
    refine (hw1_lim.comp (hy.tendsto_blasiusPsiInv hd)).congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    simp only [Function.comp_apply, blasiusW_apply, hy.blasiusPsi_blasiusPsiInv hd ht]
  exact hy.tendsto_blasiusV0_of_tendsto_blasiusV1 hd hv1_lim

/-- Product convergence `(T - t)^(i + 1) * y^(i)(t) → (d + 1) * i!` as `t → T⁻` for `1 ≤ d ≤ 10`
and `i ≤ d` (line 521). -/
theorem IsMaximalBlasiusSol.tendsto_mul_pow_iteratedDeriv_of_le_ten {d : ℕ} (hd : 1 ≤ d)
    (hd10 : d ≤ 10) {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) (i : ℕ) (hi : i ≤ d) :
    Tendsto (fun t ↦ (T - t) ^ (i + 1) * iteratedDeriv i y t) (𝓝[<] T)
      (𝓝 ((d + 1 : ℝ) * (i ! : ℝ))) := by
  have hw_lim := hy.tendsto_blasiusW_of_le_ten hd hd10
  have hu0_lim : Tendsto (blasiusU0 T y) (𝓝[<] T) (𝓝 (1 / (d + 1 : ℝ))) := by
    refine ((hy.tendsto_blasiusV0_of_le_ten hd hd10).comp
      (tendsto_blasiusPhiInv hy.1.pos)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hy.1.pos] with s hs
    simp only [Function.comp_apply, blasiusV0_apply, blasiusPhi_blasiusPhiInv hy.1.pos hs.2]
  have hu_lim : ∀ k : Fin d,
      Tendsto (fun s ↦ blasiusU d y s k) (𝓝[<] T) (𝓝 ((k.1 + 1 : ℝ) / (d + 1 : ℝ))) := fun k ↦ by
    have hwk : Tendsto (fun u ↦ blasiusW d T y u k) atTop (𝓝 ((k.1 + 1 : ℝ) / (d + 1 : ℝ))) := by
      simpa only [lvEqPt_apply] using tendsto_pi_nhds.mp hw_lim k
    have hvk : Tendsto (fun t ↦ blasiusV d T y t k) atTop (𝓝 ((k.1 + 1 : ℝ) / (d + 1 : ℝ))) := by
      refine (hwk.comp (hy.tendsto_blasiusPsiInv hd)).congr' ?_
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
      simp only [Function.comp_apply, blasiusW_apply, hy.blasiusPsi_blasiusPsiInv hd ht]
    refine (hvk.comp (tendsto_blasiusPhiInv hy.1.pos)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hy.1.pos] with s hs
    simp only [Function.comp_apply, blasiusV_apply, blasiusPhi_blasiusPhiInv hy.1.pos hs.2]
  have hu0_inv_lim : Tendsto (fun s ↦ (blasiusU0 T y s)⁻¹ ^ (i + 1)) (𝓝[<] T)
      (𝓝 ((d + 1 : ℝ) ^ (i + 1))) := by
    have hinv := hu0_lim.inv₀ (by positivity : (1 / (d + 1 : ℝ)) ≠ 0)
    rw [one_div, inv_inv] at hinv
    exact hinv.pow (i + 1)
  have hprod_lim : ∀ (j : ℕ) (hj : j ≤ d),
      Tendsto (fun s ↦ ∏ k : Fin j, blasiusU d y s (Fin.castLE hj k)) (𝓝[<] T)
        (𝓝 ((j ! : ℝ) / (d + 1 : ℝ) ^ j)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj_le : j ≤ d := Nat.le_of_succ_le hj
      have hmul := (ih hj_le).mul (hu_lim ⟨j, hj⟩)
      have hval : ((j ! : ℝ) / (d + 1 : ℝ) ^ j) * (((⟨j, hj⟩ : Fin d).1 + 1 : ℝ) / (d + 1 : ℝ)) =
          (((j + 1)! : ℝ) / (d + 1 : ℝ) ^ (j + 1)) := by
        dsimp only
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hd1]
      rw [hval] at hmul
      refine hmul.congr fun s ↦ ?_
      rw [Fin.prod_univ_castSucc]
      rfl
  have hmul_lim := hu0_inv_lim.mul (hprod_lim i hi)
  have hlim_eq : (d + 1 : ℝ) ^ (i + 1) * ((i ! : ℝ) / (d + 1 : ℝ) ^ i) =
      (d + 1 : ℝ) * (i ! : ℝ) := by
    rw [pow_succ']
    field_simp [show (d + 1 : ℝ) ≠ 0 by positivity]
  rw [hlim_eq] at hmul_lim
  refine hmul_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hy.1.pos] with s hs
  exact (hy.1.mul_pow_iteratedDeriv_eq_prod_blasiusU hi hs).symm

/-- **Theorem `thm:main` part 1 (`eq:goalstrong`, lines 96–97)**: for `1 ≤ d ≤ 10` and `i ≤ d`,
`y^(i)(t) ~ (d + 1) * i! / (T - t)^(i + 1)` as `t → T⁻`. -/
theorem IsMaximalBlasiusSol.isEquivalent_iteratedDeriv_of_le_ten {d : ℕ} (hd : 1 ≤ d)
    (hd10 : d ≤ 10) {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) (i : ℕ) (hi : i ≤ d) :
    iteratedDeriv i y ~[𝓝[<] T] fun t ↦ ((d + 1 : ℝ) * (i ! : ℝ)) / (T - t) ^ (i + 1) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hconst_ne : (d + 1 : ℝ) * (i ! : ℝ) ≠ 0 := by positivity
  have hlim := (hy.tendsto_mul_pow_iteratedDeriv_of_le_ten hd hd10 i hi).div_const
    ((d + 1 : ℝ) * (i ! : ℝ))
  rw [div_self hconst_ne] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hy.1.pos] with t ht
  dsimp only [Pi.div_apply]
  field_simp [hconst_ne, pow_ne_zero (i + 1) (sub_pos.mpr ht.2).ne']

end StrongRate

/-! ## 3. General Blow-Up Rate for All `d ≥ 1` (`eq:meanchi` and `eq:goal`) -/
section GeneralRate

/-- **Tight two-sided bounds on `y^(i)` for all `d ≥ 1` (lines 523–531)**: there exist `c, C > 0`
such that on `[t₀, T)`, `c^i / C^(i+1) ≤ (T - t)^(i+1) * y^(i)(t) ≤ C^i / c^(i+1)` for all
`i ≤ d`, and `y^(i)(t) = Θ(1 / (T - t)^(i+1))` as `t → T⁻`. -/
theorem IsMaximalBlasiusSol.exists_bounds_iteratedDeriv {d : ℕ} (hd : 1 ≤ d) {T : ℝ}
    {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ t ∈ Ico (blasiusT0 T) T, ∀ i ≤ d,
        c ^ i / C ^ (i + 1) ≤ (T - t) ^ (i + 1) * iteratedDeriv i y t ∧
          (T - t) ^ (i + 1) * iteratedDeriv i y t ≤ C ^ i / c ^ (i + 1)) ∧
      (∀ i ≤ d, iteratedDeriv i y =Θ[𝓝[<] T] fun t ↦ 1 / (T - t) ^ (i + 1)) := by
  obtain ⟨c₁, hc₁_pos, hw_ge⟩ := hy.permanence_blasiusW hd
  obtain ⟨C₀, hC₀_pos, hbd⟩ := hy.exists_uniform_bound_blasiusV hd
  let c : ℝ := min c₁ C₀
  let C : ℝ := max c₁ C₀
  have hc_pos : 0 < c := lt_min hc₁_pos hC₀_pos
  have hC_pos : 0 < C := lt_of_lt_of_le hc₁_pos (le_max_left _ _)
  have hv_ge : ∀ t ∈ Ici 0, ∀ i : Fin d, c ≤ blasiusV d T y t i := fun t ht i ↦ by
    have hmem := hw_ge (blasiusPsiInv T y t) ((hy.bijOn_blasiusPsiInv hd).mapsTo ht) i
    rw [blasiusW_apply, hy.blasiusPsi_blasiusPsiInv hd ht] at hmem
    exact (min_le_left _ _).trans hmem
  have hv0_ge : ∀ t ∈ Ici 0, c ≤ blasiusV0 T y t :=
    hy.blasiusV0_ge_of_blasiusV1_ge hd fun t ht ↦ hv_ge t ht ⟨0, hd⟩
  have hu0_bounds : ∀ s ∈ Ico (blasiusT0 T) T, c ≤ blasiusU0 T y s ∧ blasiusU0 T y s ≤ C :=
    fun s hs ↦ by
      have hu_nn : 0 ≤ blasiusPhiInv T s := blasiusPhiInv_nonneg hy.1.pos hs
      have hphi_eq : blasiusPhi T (blasiusPhiInv T s) = s := blasiusPhi_blasiusPhiInv hy.1.pos hs.2
      refine ⟨?_, ?_⟩
      · have h1 := hv0_ge (blasiusPhiInv T s) hu_nn
        rwa [blasiusV0_apply, hphi_eq] at h1
      · have h2 := (hbd (blasiusPhiInv T s) hu_nn).2.1
        rw [blasiusV0_apply, hphi_eq] at h2
        exact h2.trans (le_max_right _ _)
  have hu_bounds : ∀ s ∈ Ico (blasiusT0 T) T, ∀ i : Fin d,
      c ≤ blasiusU d y s i ∧ blasiusU d y s i ≤ C := fun s hs i ↦ by
    have hu_nn : 0 ≤ blasiusPhiInv T s := blasiusPhiInv_nonneg hy.1.pos hs
    have hphi_eq : blasiusPhi T (blasiusPhiInv T s) = s := blasiusPhi_blasiusPhiInv hy.1.pos hs.2
    refine ⟨?_, ?_⟩
    · have h1 := hv_ge (blasiusPhiInv T s) hu_nn i
      rwa [blasiusV_apply, hphi_eq] at h1
    · have h2 := ((hbd (blasiusPhiInv T s) hu_nn).2.2 i).2
      rw [blasiusV_apply, hphi_eq] at h2
      exact h2.trans (le_max_right _ _)
  have hIco_bd : ∀ s ∈ Ico (blasiusT0 T) T, ∀ i ≤ d,
      c ^ i / C ^ (i + 1) ≤ (T - s) ^ (i + 1) * iteratedDeriv i y s ∧
        (T - s) ^ (i + 1) * iteratedDeriv i y s ≤ C ^ i / c ^ (i + 1) := fun s hs i hi ↦ by
    have hs_ioo : s ∈ Ioo 0 T := ⟨lt_of_lt_of_le (blasiusT0_mem_Ioo hy.1.pos).1 hs.1, hs.2⟩
    rw [hy.1.mul_pow_iteratedDeriv_eq_prod_blasiusU hi hs_ioo]
    obtain ⟨hu0_ge, hu0_le⟩ := hu0_bounds s hs
    have hpow_ge : C⁻¹ ^ (i + 1) ≤ (blasiusU0 T y s)⁻¹ ^ (i + 1) := pow_le_pow_left₀
      (inv_nonneg.mpr hC_pos.le) ((inv_le_inv₀ hC_pos (hc_pos.trans_le hu0_ge)).mpr hu0_le) _
    have hpow_le : (blasiusU0 T y s)⁻¹ ^ (i + 1) ≤ c⁻¹ ^ (i + 1) := pow_le_pow_left₀
      (inv_nonneg.mpr (hc_pos.trans_le hu0_ge).le)
      ((inv_le_inv₀ (hc_pos.trans_le hu0_ge) hc_pos).mpr hu0_ge) _
    have hc_prod : c ^ i = ∏ _k : Fin i, c := by simp
    have hC_prod : ∏ _k : Fin i, C = C ^ i := by simp
    have hprod_ge : c ^ i ≤ ∏ k : Fin i, blasiusU d y s (Fin.castLE hi k) :=
      hc_prod ▸ Finset.prod_le_prod₀ (fun _ _ ↦ hc_pos.le) fun k _ ↦ (hu_bounds s hs _).1
    have hprod_le : ∏ k : Fin i, blasiusU d y s (Fin.castLE hi k) ≤ C ^ i :=
      hC_prod ▸ Finset.prod_le_prod₀
        (fun k _ ↦ (hc_pos.trans_le (hu_bounds s hs _).1).le) fun k _ ↦ (hu_bounds s hs _).2
    refine ⟨?_, ?_⟩
    · calc c ^ i / C ^ (i + 1) = C⁻¹ ^ (i + 1) * c ^ i := by rw [inv_pow, div_eq_inv_mul]
        _ ≤ (blasiusU0 T y s)⁻¹ ^ (i + 1) * ∏ k : Fin i, blasiusU d y s (Fin.castLE hi k) :=
            mul_le_mul hpow_ge hprod_ge (pow_nonneg hc_pos.le i)
              (pow_nonneg (inv_nonneg.mpr (hc_pos.trans_le hu0_ge).le) (i + 1))
    · calc (blasiusU0 T y s)⁻¹ ^ (i + 1) * ∏ k : Fin i, blasiusU d y s (Fin.castLE hi k)
          ≤ c⁻¹ ^ (i + 1) * C ^ i :=
            mul_le_mul hpow_le hprod_le
              (Finset.prod_nonneg fun k _ ↦ (hc_pos.trans_le (hu_bounds s hs _).1).le)
              (pow_nonneg (inv_nonneg.mpr hc_pos.le) (i + 1))
        _ = C ^ i / c ^ (i + 1) := by rw [inv_pow, div_eq_inv_mul]
  refine ⟨c, C, hc_pos, hC_pos, hIco_bd, fun i hi ↦ ?_⟩
  have hmem_nhds : Ico (blasiusT0 T) T ∈ 𝓝[<] T := Ico_mem_nhdsLT (blasiusT0_mem_Ioo hy.1.pos).2
  refine ⟨Asymptotics.IsBigO.of_bound (C ^ i / c ^ (i + 1)) ?_,
    Asymptotics.IsBigO.of_bound (C ^ (i + 1) / c ^ i) ?_⟩
  · filter_upwards [hmem_nhds] with t ht
    have ht_ioo : t ∈ Ioo 0 T := ⟨lt_of_lt_of_le (blasiusT0_mem_Ioo hy.1.pos).1 ht.1, ht.2⟩
    have hpow_pos : 0 < (T - t) ^ (i + 1) := pow_pos (sub_pos.mpr ht.2) (i + 1)
    rw [Real.norm_eq_abs, abs_of_pos (hy.1.iteratedDeriv_pos_of_mem_Ioo hi ht_ioo),
      Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpow_pos), mul_one_div, le_div_iff₀ hpow_pos,
      mul_comm]
    exact (hIco_bd t ht i hi).2
  · filter_upwards [hmem_nhds] with t ht
    have ht_ioo : t ∈ Ioo 0 T := ⟨lt_of_lt_of_le (blasiusT0_mem_Ioo hy.1.pos).1 ht.1, ht.2⟩
    have hpow_pos : 0 < (T - t) ^ (i + 1) := pow_pos (sub_pos.mpr ht.2) (i + 1)
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpow_pos), Real.norm_eq_abs,
      abs_of_pos (hy.1.iteratedDeriv_pos_of_mem_Ioo hi ht_ioo)]
    have hc_pow_pos : 0 < c ^ i / C ^ (i + 1) := by positivity
    have h1 : (C ^ (i + 1) / c ^ i) * iteratedDeriv i y t =
        ((T - t) ^ (i + 1) * iteratedDeriv i y t) / (c ^ i / C ^ (i + 1)) *
          (1 / (T - t) ^ (i + 1)) := by
      field_simp [hpow_pos.ne', hc_pos.ne', hC_pos.ne']
    rw [h1]
    exact le_mul_of_one_le_left (one_div_pos.mpr hpow_pos).le
      ((one_le_div hc_pow_pos).mpr (hIco_bd t ht i hi).1)

/-- **Theorem `thm:main` part 2a (line 100)**: for every `d ≥ 1` and `i ≤ d`,
`y^(i)(t) = Θ(1 / (T - t)^(i + 1))` as `t → T⁻`. -/
theorem IsMaximalBlasiusSol.theta_iteratedDeriv {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) (i : ℕ) (hi : i ≤ d) :
    iteratedDeriv i y =Θ[𝓝[<] T] fun t ↦ 1 / (T - t) ^ (i + 1) := by
  obtain ⟨_, _, _, _, _, htheta⟩ := hy.exists_bounds_iteratedDeriv hd
  exact htheta i hi

/-- **Cesàro rate of the Lotka–Volterra time change (`eq:meanchi`, lines 540–553)**:
for every `d ≥ 1`, `ψ(t) / t → 1 / (d + 1)` as `t → ∞`. -/
theorem IsMaximalBlasiusSol.tendsto_blasiusPsi_div {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) :
    Tendsto (fun t ↦ blasiusPsi T y t / t) atTop (𝓝 (1 / (d + 1 : ℝ))) := by
  obtain ⟨c, hc_pos, hw_ge⟩ := hy.permanence_blasiusW hd
  obtain ⟨C, _, hbd⟩ := hy.exists_uniform_bound_blasiusV hd
  have hw1_cesaro : Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, blasiusW d T y s ⟨0, hd⟩)
      atTop (𝓝 (1 / (d + 1 : ℝ))) := by
    simpa only [Fin.val_zero, Nat.cast_zero, zero_add] using hy.cesaro_blasiusW hd ⟨0, hd⟩
  have hv0_ge : ∀ r ∈ Ici 0, c ≤ blasiusV0 T y r :=
    hy.blasiusV0_ge_of_blasiusV1_ge hd fun r hr ↦ by
      have hmem := hw_ge (blasiusPsiInv T y r) ((hy.bijOn_blasiusPsiInv hd).mapsTo hr) ⟨0, hd⟩
      rwa [blasiusW_apply, hy.blasiusPsi_blasiusPsiInv hd hr] at hmem
  have hv0_0_pos : 0 < blasiusV0 T y 0 := hy.1.blasiusV0_pos_of_gt_neg_one (by norm_num)
  let M_log : ℝ := max |Real.log (c / blasiusV0 T y 0)| |Real.log (C / blasiusV0 T y 0)|
  have hlog_bd : ∀ t ∈ Ici 0,
      |Real.log (blasiusV0 T y (blasiusPsi T y t) / blasiusV0 T y 0)| ≤ M_log := fun t ht ↦ by
    have hpsi_nn : 0 ≤ blasiusPsi T y t := hy.blasiusPsi_nonneg hd ht
    have hlow := Real.log_le_log (div_pos hc_pos hv0_0_pos)
      (div_le_div_of_nonneg_right (hv0_ge _ hpsi_nn) hv0_0_pos.le)
    have hup := Real.log_le_log
      (div_pos (hy.1.blasiusV0_pos_of_gt_neg_one (by linarith)) hv0_0_pos)
      (div_le_div_of_nonneg_right (hbd _ hpsi_nn).2.1 hv0_0_pos.le)
    refine abs_le.mpr ⟨?_, ?_⟩
    · dsimp only [M_log]
      linarith [neg_le_abs (Real.log (c / blasiusV0 T y 0)),
        le_max_left |Real.log (c / blasiusV0 T y 0)| |Real.log (C / blasiusV0 T y 0)|]
    · exact hup.trans ((le_abs_self _).trans (le_max_right _ _))
  have hdiv_zero : Tendsto (fun t : ℝ ↦ M_log / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlog_tendsto : Tendsto
      (fun t ↦ t⁻¹ * Real.log (blasiusV0 T y (blasiusPsi T y t) / blasiusV0 T y 0))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hdiv_zero.neg) hdiv_zero ?_ ?_
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t (ht : 0 < t)
      have h1 := (abs_le.mp (hlog_bd t ht.le)).1
      calc -(M_log / t) = t⁻¹ * (-M_log) := by ring
        _ ≤ t⁻¹ * Real.log (blasiusV0 T y (blasiusPsi T y t) / blasiusV0 T y 0) :=
            mul_le_mul_of_nonneg_left h1 (inv_pos.mpr ht).le
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t (ht : 0 < t)
      have h2 := (abs_le.mp (hlog_bd t ht.le)).2
      calc t⁻¹ * Real.log (blasiusV0 T y (blasiusPsi T y t) / blasiusV0 T y 0)
          ≤ t⁻¹ * M_log := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr ht).le
        _ = M_log / t := by ring
  have hsum := hw1_cesaro.add hlog_tendsto
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t (ht : 0 < t)
  have hv0_psi_ne : blasiusV0 T y (blasiusPsi T y t) ≠ 0 :=
    (hy.1.blasiusV0_pos_of_gt_neg_one (by linarith [hy.blasiusPsi_nonneg hd ht.le])).ne'
  have h1 := hy.integral_blasiusW1_eq hd ht.le
  have h2 := hy.log_blasiusV0_sub_eq hd ht.le
  rw [← Real.log_div hv0_psi_ne hv0_0_pos.ne'] at h2
  rw [h1]
  have h3 : blasiusPsi T y t =
      (∫ r in (0 : ℝ)..blasiusPsi T y t, blasiusV d T y r ⟨0, hd⟩ / blasiusV0 T y r) +
        Real.log (blasiusV0 T y (blasiusPsi T y t) / blasiusV0 T y 0) := by linarith
  conv_rhs => rw [h3, div_eq_inv_mul, mul_add]

/-- **Logarithmic integral limit (`eq:goal` ratio, lines 533–554)**: for every `d ≥ 1`,
`(∫_0^t y(s) ds) / log (1 / (T - t)) → d + 1` as `t → T⁻`. -/
theorem IsMaximalBlasiusSol.tendsto_integral_div_log {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) :
    Tendsto (fun t ↦ (∫ s in (0 : ℝ)..t, y s) / Real.log (1 / (T - t)))
      (𝓝[<] T) (𝓝 (d + 1 : ℝ)) := by
  have hpsi_inv_div : Tendsto (fun u ↦ blasiusPsiInv T y u / u) atTop (𝓝 (d + 1 : ℝ)) := by
    have hcomp := ((hy.tendsto_blasiusPsi_div hd).comp
      (hy.tendsto_blasiusPsiInv hd)).inv₀ (by positivity : (1 / (d + 1 : ℝ)) ≠ 0)
    rw [one_div, inv_inv] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u (hu : 0 < u)
    dsimp only [Function.comp_apply]
    rw [hy.blasiusPsi_blasiusPsiInv hd hu.le, inv_div]
  have hu_lim : Tendsto (fun s ↦ blasiusPsiInv T y (blasiusPhiInv T s) /
      Real.log (1 / (T - s))) (𝓝[<] T) (𝓝 (d + 1 : ℝ)) := by
    have hratio : Tendsto (fun u : ℝ ↦ u / ((1 + u) - Real.log T)) atTop (𝓝 1) := by
      have hev : (fun u : ℝ ↦ u / ((1 + u) - Real.log T)) =ᶠ[atTop]
          fun u : ℝ ↦ (1 + (1 - Real.log T) / u)⁻¹ := by
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u (hu : 0 < u)
        field_simp [hu.ne']
        ring
      have hden : Tendsto (fun u : ℝ ↦ 1 + (1 - Real.log T) / u) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      rw [add_zero] at hden
      have hinv : Tendsto (fun u : ℝ ↦ (1 + (1 - Real.log T) / u)⁻¹) atTop (𝓝 (1 : ℝ)) := by
        simpa only [inv_one] using hden.inv₀ one_ne_zero
      exact hinv.congr' hev.symm
    have hprod := (hpsi_inv_div.mul hratio).comp (tendsto_blasiusPhiInv hy.1.pos)
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ico_mem_nhdsLT (blasiusT0_mem_Ioo hy.1.pos).2,
      (tendsto_blasiusPhiInv hy.1.pos).eventually_gt_atTop 0] with s hs hphi_pos
    have hlog_eq : Real.log (1 / (T - s)) = (1 + blasiusPhiInv T s) - Real.log T := by
      conv_lhs => rw [← blasiusPhi_blasiusPhiInv hy.1.pos hs.2]
      exact real_log_inv_sub_blasiusPhi hy.1.pos (blasiusPhiInv T s)
    dsimp only [Function.comp_apply]
    rw [hlog_eq, div_mul_div_cancel₀ hphi_pos.ne']
  have hlog_atTop : Tendsto (fun s ↦ Real.log (1 / (T - s))) (𝓝[<] T) atTop := by
    have hinv : Tendsto (fun s : ℝ ↦ (T - s)⁻¹) (𝓝[<] T) atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have hc : Tendsto (fun s : ℝ ↦ T - s) (𝓝 T) (𝓝 (T - T)) :=
          (continuous_const.sub continuous_id).tendsto T
        rw [sub_self] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s (hs : s < T); exact sub_pos.mpr hs
    exact (Real.tendsto_log_atTop.comp hinv).congr fun s ↦ by
      simp only [Function.comp_apply, one_div]
  have htot := ((tendsto_const_nhds (x := ∫ r in (0 : ℝ)..blasiusT0 T, y r)).div_atTop
    hlog_atTop).add hu_lim
  rw [zero_add] at htot
  refine htot.congr' ?_
  filter_upwards [Ico_mem_nhdsLT (blasiusT0_mem_Ioo hy.1.pos).2] with s hs
  have ht0_pos : 0 ≤ blasiusT0 T := (blasiusT0_mem_Ioo hy.1.pos).1.le
  have hint1 : IntervalIntegrable y volume 0 (blasiusT0 T) :=
    (hy.1.continuousOn.mono
      (Icc_subset_Ico_right (blasiusT0_mem_Ioo hy.1.pos).2)).intervalIntegrable_of_Icc ht0_pos
  have hint2 : IntervalIntegrable y volume (blasiusT0 T) s :=
    (hy.1.continuousOn.mono ((Icc_subset_Ico_right hs.2).trans
      (Ico_subset_Ico_left ht0_pos))).intervalIntegrable_of_Icc hs.1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hphi_int : ∫ r in blasiusT0 T..s, y r = blasiusPsiInv T y (blasiusPhiInv T s) := by
    conv_lhs => rw [← blasiusPhi_blasiusPhiInv hy.1.pos hs.2]
    exact hy.integral_blasiusPhi_eq_blasiusPsiInv (blasiusPhiInv_nonneg hy.1.pos hs)
  rw [← hsplit, hphi_int, add_div]

/-- **Theorem `thm:main` part 2b (`eq:goal`, lines 102–104)**: for every `d ≥ 1`,
`∫_0^t y(s) ds ~ (d + 1) * log (1 / (T - t))` as `t → T⁻`. -/
theorem IsMaximalBlasiusSol.isEquivalent_integral {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) :
    (fun t ↦ ∫ s in (0 : ℝ)..t, y s) ~[𝓝[<] T] fun t ↦ (d + 1 : ℝ) * Real.log (1 / (T - t)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlim := (hy.tendsto_integral_div_log hd).div_const (d + 1 : ℝ)
  rw [div_self (by positivity : (d + 1 : ℝ) ≠ 0)] at hlim
  refine hlim.congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [div_div, mul_comm (Real.log _)]

end GeneralRate

/-! ## 4. Main Theorem (`thm:main`) and Non-Vacuity Witnesses -/
section MainTheorem

/-- **Theorem `thm:main` for a given maximal solution (lines 91–106)**: every maximal Blasius
solution `(T, y)` in dimension `d ≥ 1` blows up at finite time `T > 0`, satisfies `eq:goalstrong`
when `d ≤ 10`, and unconditionally satisfies `y^(i) = Θ((T - t)^{-(i+1)})` (`i ≤ d`),
`eq:meanchi`, and `eq:goal`. -/
theorem IsMaximalBlasiusSol.main {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) :
    0 < T ∧
    Tendsto y (𝓝[<] T) atTop ∧
    (d ≤ 10 → ∀ i ≤ d,
      iteratedDeriv i y ~[𝓝[<] T] fun t ↦ ((d + 1 : ℝ) * (i ! : ℝ)) / (T - t) ^ (i + 1)) ∧
    (∀ i ≤ d, iteratedDeriv i y =Θ[𝓝[<] T] fun t ↦ 1 / (T - t) ^ (i + 1)) ∧
    Tendsto (fun t ↦ blasiusPsi T y t / t) atTop (𝓝 (1 / (d + 1 : ℝ))) ∧
    ((fun t ↦ ∫ s in (0 : ℝ)..t, y s) ~[𝓝[<] T]
      fun t ↦ (d + 1 : ℝ) * Real.log (1 / (T - t))) :=
  ⟨hy.1.pos, hy.tendsto_atTop, fun hd10 i hi ↦ hy.isEquivalent_iteratedDeriv_of_le_ten hd hd10 i hi,
    fun i hi ↦ hy.theta_iteratedDeriv hd i hi, hy.tendsto_blasiusPsi_div hd,
    hy.isEquivalent_integral hd⟩

/-- **Theorem `thm:main` (lines 91–106)**: for every `d ≥ 1`, there exists a finite blow-up time
`T > 0` and maximal solution `y` of `eq:cauchy` satisfying `y(t) → ∞` as `t → T⁻`, `eq:goalstrong`
for `d ≤ 10`, and `y^(i)(t) = Θ(1 / (T - t)^(i+1))` (`i ≤ d`) together with `eq:goal` for all
`d ≥ 1`. -/
theorem thm_main {d : ℕ} (hd : 1 ≤ d) :
    ∃ T > (0 : ℝ), ∃ y : ℝ → ℝ,
      IsMaximalBlasiusSol d T y ∧
      Tendsto y (𝓝[<] T) atTop ∧
      (d ≤ 10 → ∀ i ≤ d,
        iteratedDeriv i y ~[𝓝[<] T] fun t ↦ ((d + 1 : ℝ) * (i ! : ℝ)) / (T - t) ^ (i + 1)) ∧
      (∀ i ≤ d, iteratedDeriv i y =Θ[𝓝[<] T] fun t ↦ 1 / (T - t) ^ (i + 1)) ∧
      ((fun t ↦ ∫ s in (0 : ℝ)..t, y s) ~[𝓝[<] T]
        fun t ↦ (d + 1 : ℝ) * Real.log (1 / (T - t))) := by
  obtain ⟨T, hT, y, hy, hlim⟩ := exists_isMaximalBlasiusSol hd
  obtain ⟨_, _, hstrong, htheta, _, hgoal⟩ := hy.main hd
  exact ⟨T, hT, y, hy, hlim, hstrong, htheta, hgoal⟩

/-- **Joint non-vacuity witness (`d = 1`)**: the explicit solution
`y(t) = √2 * tan (t / √2)` on `[0, π / √2)` simultaneously realizes `IsMaximalBlasiusSol 1`,
`prop:climax` permanence, limit, and Cesàro convergence, `eq:goalstrong`, `Θ` bounds,
`eq:meanchi`, and `eq:goal`. -/
theorem thm_main_one_witness :
    let T := Real.pi / Real.sqrt 2
    IsMaximalBlasiusSol 1 T blasiusSolOne ∧
    (∃ c > (0 : ℝ), ∀ t ∈ Ici 0, ∀ i : Fin 1, c ≤ blasiusW 1 T blasiusSolOne t i) ∧
    (∀ i : Fin 1, Tendsto (fun t ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, blasiusW 1 T blasiusSolOne s i)
      atTop (𝓝 ((i.1 + 1 : ℝ) / (1 + 1 : ℝ)))) ∧
    (∀ i ≤ 1, iteratedDeriv i blasiusSolOne ~[𝓝[<] T]
      fun t ↦ (2 * (i ! : ℝ)) / (T - t) ^ (i + 1)) ∧
    ((fun t ↦ ∫ s in (0 : ℝ)..t, blasiusSolOne s) ~[𝓝[<] T]
      fun t ↦ 2 * Real.log (1 / (T - t))) := by
  intro T
  have hy := isMaximalBlasiusSol_one
  obtain ⟨_, hperm, hcesaro⟩ := hy.prop_climax le_rfl
  obtain ⟨_, _, hstrong, _, _, hgoal⟩ := hy.main le_rfl
  refine ⟨hy, hperm, ?_, fun i hi ↦ ?_, ?_⟩
  · intro i
    simpa only [Nat.cast_one] using hcesaro i
  · simpa only [Nat.cast_one, one_add_one_eq_two] using hstrong (by decide) i hi
  · simpa only [Nat.cast_one, one_add_one_eq_two] using hgoal

/-- **Joint non-vacuity witness (`d = 11`, beyond Goh's `d ≤ 10` barrier)**: at `d = 11`, a
maximal Blasius solution `(T, y)` jointly realizes finite-time blow-up, permanence of `blasiusW`,
`eq:meanchi` (`ψ(t) / t → 1 / 12`), tight `Θ((T - t)^{-(i+1)})` bounds (`i ≤ 11`), and `eq:goal`. -/
theorem thm_main_d11_witness :
    ∃ T > (0 : ℝ), ∃ y : ℝ → ℝ,
      IsMaximalBlasiusSol 11 T y ∧
      Tendsto y (𝓝[<] T) atTop ∧
      (∃ c > (0 : ℝ), ∀ t ∈ Ici 0, ∀ i : Fin 11, c ≤ blasiusW 11 T y t i) ∧
      Tendsto (fun t ↦ blasiusPsi T y t / t) atTop (𝓝 (1 / 12 : ℝ)) ∧
      (∀ i ≤ 11, iteratedDeriv i y =Θ[𝓝[<] T] fun t ↦ 1 / (T - t) ^ (i + 1)) ∧
      ((fun t ↦ ∫ s in (0 : ℝ)..t, y s) ~[𝓝[<] T]
        fun t ↦ 12 * Real.log (1 / (T - t))) := by
  obtain ⟨T, hT, y, hy, _⟩ := exists_isMaximalBlasiusSol (d := 11) (by omega)
  obtain ⟨_, hlim, _, htheta, hpsi, hgoal⟩ := hy.main (by omega)
  refine ⟨T, hT, y, hy, hlim, hy.permanence_blasiusW (by omega), ?_, htheta, ?_⟩
  · convert hpsi using 2; norm_num
  · convert hgoal using 2; norm_num

/-- **Exact `d = 1` asymptotic rate (lines 61–62)**:
`blasiusSolOne(t) ~ 2 / (π / √2 - t)` as `t → (π / √2)⁻`. -/
theorem isEquivalent_blasiusSolOne :
    blasiusSolOne ~[𝓝[<] (Real.pi / Real.sqrt 2)] fun t ↦ 2 / (Real.pi / Real.sqrt 2 - t) := by
  simpa only [iteratedDeriv_zero, Nat.cast_one, one_add_one_eq_two, Nat.factorial_zero,
    Nat.cast_one, mul_one, zero_add, pow_one] using
    isMaximalBlasiusSol_one.isEquivalent_iteratedDeriv_of_le_ten le_rfl (by omega) 0 (by omega)

end MainTheorem

end Papers.arxiv_2502_15673.ODE
