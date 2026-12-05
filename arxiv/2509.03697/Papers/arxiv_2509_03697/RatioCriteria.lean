module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Rezzouk, "Criticality of the abelian
   sandpile in dimension 1", arXiv:2509.03697 (v1), https://arxiv.org/abs/2509.03697. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Papers.arxiv_2509_03697.Barycenter

/-!
# Ratio Criteria $x_{n+1}/x_n^2$, Double-Exponential Threshold, and Criticality Examples

Formalization of Section 5.4 (`\label{subsec:characterization ratio}`), Theorems 2.10–2.11,
Remark 2.12, Corollaries 2.13–2.14 (including the telescoping product identity
`prod_one_add_pow_two_pow_div`, `\eqref{eq:product_identity}`), Examples 2.16–2.17, Remark 2.18,
and the Section 2.2 spacing-monotonicity counterexample from `arXiv:2509.03697v1`.
-/

@[expose] public section

namespace Papers.arxiv_2509_03697

open Filter Function Set
open scoped BigOperators Topology

/-! ### 1. Theorem 2.10 (`\label{thm:Notc}`): Non-criticality when $\limsup x_{n+1}/x_n^2 < 1$ -/
/-- Auxiliary ratio function $f_k(x) = \frac{x}{x_k(1 + x_k(1 - x_k/x))}$ from equation (24). -/
noncomputable def ratioTestFun (xk x : ℝ) : ℝ := x / (xk * (1 + xk * (1 - xk / x)))
theorem ratioTestFun_def (xk x : ℝ) : ratioTestFun xk x = x / (xk * (1 + xk * (1 - xk / x))) := rfl
/-- The $k$-th term $B_k = x_{k+1} \prod_{r=1}^k \frac{1}{1 + x_r(1 - x_r/x_{r+1})}$ (line 1217).
-/
noncomputable def upperRatioTerm (x : ℕ → ℤ) (k : ℕ) : ℝ := (x (k + 1) : ℝ) *
    ∏ r ∈ Finset.Icc 1 k, (1 / (1 + (x r : ℝ) * (1 - (x r : ℝ) / (x (r + 1) : ℝ))))
theorem upperRatioTerm_def (x : ℕ → ℤ) (k : ℕ) : upperRatioTerm x k = (x (k + 1) : ℝ) *
      ∏ r ∈ Finset.Icc 1 k, (1 / (1 + (x r : ℝ) * (1 - (x r : ℝ) / (x (r + 1) : ℝ)))) := rfl
private lemma one_add_mul_one_sub_div_pos {x : ℕ → ℤ} (hx : IsTrapSeq x) {r : ℕ} (hr : 1 ≤ r) :
    (0 : ℝ) < 1 + (x r : ℝ) * (1 - (x r : ℝ) / (x (r + 1) : ℝ)) := by
  have hxr : (0 : ℝ) < (x r : ℝ) := hx.cast_pos hr
  have hlt : (x r : ℝ) < (x (r + 1) : ℝ) := (by exact_mod_cast hx.2 r hr)
  have hdiv : (x r : ℝ) / (x (r + 1) : ℝ) < 1 := (div_lt_one (hx.cast_pos (by omega))).mpr hlt
  nlinarith
/-- For a trap sequence $x$, every term `upperRatioTerm x k` is strictly positive. -/
theorem IsTrapSeq.upperRatioTerm_pos {x : ℕ → ℤ} (hx : IsTrapSeq x) (k : ℕ) :
    0 < upperRatioTerm x k := by
  rw [upperRatioTerm_def]; refine mul_pos (hx.cast_pos (by omega)) (Finset.prod_pos fun r hr ↦ ?_)
  have hpos := one_add_mul_one_sub_div_pos hx (Finset.mem_Icc.mp hr).1; positivity
/-- Consecutive terms of `upperRatioTerm` satisfy $B_{k+1} = B_k \cdot f_{k+1}(x_{k+2})$. -/
theorem upperRatioTerm_succ_eq {x : ℕ → ℤ} (hx : IsTrapSeq x) (k : ℕ) : upperRatioTerm x (k + 1) =
      upperRatioTerm x k * ratioTestFun (x (k + 1) : ℝ) (x (k + 2) : ℝ) := by
  rw [upperRatioTerm_def, upperRatioTerm_def, ratioTestFun_def]
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := (by ext; simp; omega)
  rw [hIcc, Finset.prod_insert (by simp)]
  have hxk1 : (x (k + 1) : ℝ) ≠ 0 := (hx.cast_pos (by omega)).ne'
  have hden : 1 + (x (k + 1) : ℝ) * (1 - (x (k + 1) : ℝ) / (x (k + 2) : ℝ)) ≠ 0 :=
    (one_add_mul_one_sub_div_pos hx (by omega)).ne'
  field_simp [hxk1, hden]
/-- Consecutive ratio identity $B_{k+1} / B_k = f_{k+1}(x_{k+2})$ (Section 5.4, line 1223). -/
theorem upperRatioTerm_succ_div {x : ℕ → ℤ} (hx : IsTrapSeq x) (k : ℕ) :
    upperRatioTerm x (k + 1) / upperRatioTerm x k =
      ratioTestFun (x (k + 1) : ℝ) (x (k + 2) : ℝ) := by
  rw [upperRatioTerm_succ_eq hx k, mul_div_cancel_left₀ _ (hx.upperRatioTerm_pos k).ne']
/-- Termwise majorization $R_k^{(n)} (x_{k+1} - x_k) \le B_k$ for $1 \le k \le n$. -/
theorem tailR_mul_sub_le_upperRatioTerm {x : ℕ → ℤ} (hx : IsTrapSeq x) {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    tailR x n k * ((x (k + 1) : ℝ) - (x k : ℝ)) ≤ upperRatioTerm x k := by
  rw [upperRatioTerm_def, mul_comm (x (k + 1) : ℝ)]
  have hxk : (0 : ℝ) < (x k : ℝ) := hx.cast_pos hk
  calc tailR x n k * ((x (k + 1) : ℝ) - (x k : ℝ))
      ≤ tailR x n k * (x (k + 1) : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) (hx.tailR_nonneg n k)
    _ ≤ (∏ r ∈ Finset.Icc 1 k, (1 / (1 + (x r : ℝ) * (1 - (x r : ℝ) / (x (r + 1) : ℝ))))) *
          (x (k + 1) : ℝ) :=
        mul_le_mul_of_nonneg_right (tailR_le_prod_inv hx (le_trans hk hkn) hkn)
          (hx.cast_pos (by omega)).le
/-- Explicit evaluation $f_k(x_k + 1) = \frac{(x_k + 1)^2}{x_k(2x_k + 1)}$ (line 1232). -/
theorem ratioTestFun_add_one {xk : ℝ} (hxk : 0 < xk) :
    ratioTestFun xk (xk + 1) = (xk + 1) ^ 2 / (xk * (2 * xk + 1)) := by
  rw [ratioTestFun_def]; have h1 : xk + 1 ≠ 0 := (by linarith)
  have hsub : 1 - xk / (xk + 1) = 1 / (xk + 1) := (by rw [one_sub_div h1]; ring)
  have hden : 1 + xk * (1 / (xk + 1)) = (2 * xk + 1) / (xk + 1) := by
    rw [mul_one_div, one_add_div h1]; ring
  rw [hsub, hden, ← mul_div_assoc, div_div_eq_mul_div, sq]
/-- Uniform upper bound $f_k(x_k + 1) \le 9/10$ for $x_k \ge 2$ (Section 5.4, line 1234). -/
theorem ratioTestFun_add_one_le {xk : ℝ} (hxk : 2 ≤ xk) : ratioTestFun xk (xk + 1) ≤ 9 / 10 := by
  rw [ratioTestFun_add_one (by linarith), div_le_iff₀ (by positivity)]; nlinarith
/-- Uniform ratio bound for Theorem 2.10: if $x_k \ge 2$, $\beta \in (0, 1)$, $\beta x_k \ge 2$,
and $x_k + 1 \le x \le \beta x_k^2$, then $f_k(x) \le \max(9/10, 2\beta/(1+\beta)) < 1$. -/
theorem ratioTestFun_le_of_le_mul_sq {xk x β : ℝ} (hxk : 2 ≤ xk) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβxk : 2 ≤ β * xk) (hlo : xk + 1 ≤ x) (hhi : x ≤ β * xk ^ 2) :
    ratioTestFun xk x ≤ max (9 / 10) (2 * β / (1 + β)) := by
  set t := xk / x; set a := 1 / (β * xk); set b := xk / (xk + 1)
  set g : ℝ → ℝ := fun u ↦ u * (1 + xk * (1 - u))
  have hx_pos : 0 < x := (by linarith); have hxk_pos : 0 < xk := (by linarith)
  have hat : a ≤ t := by
    dsimp [a, t]; have h1 : 1 / (β * xk) = xk / (β * xk ^ 2) := by
      have : xk ≠ 0 := hxk_pos.ne'; have : β ≠ 0 := hβ0.ne'; field_simp
    rw [h1]; exact div_le_div_of_nonneg_left hxk_pos.le hx_pos hhi
  have htb : t ≤ b := div_le_div_of_nonneg_left hxk_pos.le (by linarith) hlo
  have hga : (1 + β) / (2 * β) ≤ g a := by
    have hdiff : g a - (1 + β) / (2 * β) = (1 - β) * (β * xk - 2) / (2 * β ^ 2 * xk) := by
      dsimp [g, a]; have : xk ≠ 0 := hxk_pos.ne'; have : β ≠ 0 := hβ0.ne'; field_simp; ring
    have hnonneg : 0 ≤ (1 - β) * (β * xk - 2) / (2 * β ^ 2 * xk) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  have hgb : 10 / 9 ≤ g b := by
    have hgb_eq : g b = xk * (2 * xk + 1) / (xk + 1) ^ 2 := by
      dsimp [g, b]; have : xk + 1 ≠ 0 := (by linarith); field_simp; ring
    rw [hgb_eq, le_div_iff₀ (by positivity)]; nlinarith
  set m := min (10 / 9) ((1 + β) / (2 * β))
  have hm_pos : 0 < m := lt_min (by norm_num) (by positivity)
  have hma : m ≤ g a := le_trans (min_le_right _ _) hga
  have hmb : m ≤ g b := le_trans (min_le_left _ _) hgb; have hgt : m ≤ g t := by
    rcases eq_or_lt_of_le (le_trans hat htb) with hab | hab
    · exact (le_antisymm (hab ▸ htb) hat) ▸ hma
    · have hid : (b - a) * g t =
          (b - t) * g a + (t - a) * g b + xk * (b - a) * (t - a) * (b - t) := by dsimp [g]; ring
      have hquad : 0 ≤ xk * (b - a) * (t - a) * (b - t) :=
        mul_nonneg (mul_nonneg (mul_nonneg hxk_pos.le (by linarith)) (by linarith)) (by linarith)
      have hcomb : (b - a) * m ≤ (b - a) * g t := by
        calc (b - a) * m = (b - t) * m + (t - a) * m := by ring
          _ ≤ (b - t) * g a + (t - a) * g b :=
            add_le_add (mul_le_mul_of_nonneg_left hma (by linarith))
              (mul_le_mul_of_nonneg_left hmb (by linarith))
          _ ≤ (b - a) * g t := by linarith
      exact le_of_mul_le_mul_left hcomb (by linarith)
  have hrf : ratioTestFun xk x = 1 / g t := by
    rw [ratioTestFun_def]; dsimp [g, t]; have : x ≠ 0 := hx_pos.ne'; field_simp
  rw [hrf]; refine le_trans (one_div_le_one_div_of_le hm_pos hgt) ?_; dsimp only [m]
  rcases min_cases (10 / 9 : ℝ) ((1 + β) / (2 * β)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin, one_div_div]; exact le_max_left _ _
  · rw [hmin, one_div_div]; exact le_max_right _ _
/-- If eventually $x_{n+1} / x_n^2 \le \beta < 1$, then `upperRatioTerm x` is summable. -/
theorem summable_upperRatioTerm_of_eventually_le {x : ℕ → ℤ} (hx : IsTrapSeq x) {β : ℝ}
    (hβ : β < 1) (hev : ∀ᶠ n in atTop, (x (n + 1) : ℝ) / (x n : ℝ) ^ 2 ≤ β) :
    Summable (upperRatioTerm x) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev; set β' := max β (1 / 2)
  have hβ'0 : 0 < β' := lt_of_lt_of_le (by norm_num) (le_max_right β (1 / 2))
  have hβ'1 : β' < 1 := max_lt hβ (by norm_num); set γ := max (9 / 10 : ℝ) (2 * β' / (1 + β'))
  have hγ0 : 0 ≤ γ := le_trans (by norm_num) (le_max_left _ _)
  have hγ1 : γ < 1 := max_lt (by norm_num) ((div_lt_one (by linarith)).mpr (by linarith))
  set K := max (max N₀ 2) (Nat.ceil (2 / β') + 1)
  have hstep : ∀ k ≥ K, upperRatioTerm x (k + 1) ≤ γ * upperRatioTerm x k := by
    intro k hk; have hk1 : 1 ≤ k + 1 := (by omega); have hxk1_ge : (2 : ℝ) ≤ (x (k + 1) : ℝ) := by
      exact_mod_cast le_trans (by omega : (2 : ℤ) ≤ k + 1) (hx.le_self hk1)
    have hβxk1 : 2 ≤ β' * (x (k + 1) : ℝ) := by
      have hk_ceil : Nat.ceil (2 / β') ≤ k + 1 := (by omega)
      have hceil : 2 / β' ≤ (k + 1 : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hk_ceil)
      have hle : (k + 1 : ℝ) ≤ (x (k + 1) : ℝ) := (by exact_mod_cast hx.le_self hk1)
      linarith [(div_le_iff₀' hβ'0).mp (le_trans hceil hle)]
    have hlo : (x (k + 1) : ℝ) + 1 ≤ (x (k + 2) : ℝ) := (by exact_mod_cast hx.2 (k + 1) hk1)
    have hhi : (x (k + 2) : ℝ) ≤ β' * (x (k + 1) : ℝ) ^ 2 :=
      (div_le_iff₀ (by positivity)).mp (le_trans (hN₀ (k + 1) (by omega)) (le_max_left β (1 / 2)))
    have hrf := ratioTestFun_le_of_le_mul_sq hxk1_ge hβ'0 hβ'1 hβxk1 hlo hhi
    rw [upperRatioTerm_succ_eq hx k, mul_comm γ]
    exact mul_le_mul_of_nonneg_left hrf (hx.upperRatioTerm_pos k).le
  have hpow : ∀ m : ℕ, upperRatioTerm x (m + K) ≤ upperRatioTerm x K * γ ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_add, pow_succ]
      calc upperRatioTerm x (m + K + 1)
          ≤ γ * upperRatioTerm x (m + K) := hstep (m + K) (by omega)
        _ ≤ γ * (upperRatioTerm x K * γ ^ m) := mul_le_mul_of_nonneg_left ih hγ0
        _ = upperRatioTerm x K * (γ ^ m * γ) := by ring
  rw [← summable_nat_add_iff K]
  exact Summable.of_nonneg_of_le (fun m ↦ (hx.upperRatioTerm_pos (m + K)).le) hpow
    ((summable_geometric_of_lt_one hγ0 hγ1).mul_left (upperRatioTerm x K))
private lemma sum_tailR_le_tsum_upperRatioTerm {x : ℕ → ℤ} (hx : IsTrapSeq x)
    (hsum : Summable (upperRatioTerm x)) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, tailR x n k * ((x (k + 1) : ℝ) - (x k : ℝ)) ≤
      ∑' k, upperRatioTerm x k := le_trans
    (Finset.sum_le_sum fun _ hk ↦
      tailR_mul_sub_le_upperRatioTerm hx (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)
    (hsum.sum_le_tsum (Finset.Icc 1 n) (fun j _ ↦ (hx.upperRatioTerm_pos j).le))
/-- **Theorem 2.10 (`\label{thm:Notc}`, boundedness of $a_n$ under explicit ratio bound)**. -/
theorem bddAbove_range_seqA_of_eventually_div_sq_le {x : ℕ → ℤ} (hx : IsTrapSeq x) {β : ℝ}
    (hβ : β < 1) (hev : ∀ᶠ n in atTop, (x (n + 1) : ℝ) / (x n : ℝ) ^ 2 ≤ β) :
    BddAbove (Set.range (seqA x)) :=
  bddAbove_range_seqA_of_sum_tailR_le hx fun n _ ↦
    sum_tailR_le_tsum_upperRatioTerm hx (summable_upperRatioTerm_of_eventually_le hx hβ hev) n
/-- **Theorem 2.10 (`\label{thm:Notc}`, non-criticality under explicit ratio bound)**. -/
theorem not_tendsto_seqA_atTop_of_eventually_div_sq_le {x : ℕ → ℤ} (hx : IsTrapSeq x) {β : ℝ}
    (hβ : β < 1) (hev : ∀ᶠ n in atTop, (x (n + 1) : ℝ) / (x n : ℝ) ^ 2 ≤ β) :
    ¬ Tendsto (seqA x) atTop atTop :=
  not_tendsto_seqA_atTop_of_sum_tailR_le hx fun n _ ↦
    sum_tailR_le_tsum_upperRatioTerm hx (summable_upperRatioTerm_of_eventually_le hx hβ hev) n
private lemma exists_eventually_div_sq_le_of_limsup_lt_one {x : ℕ → ℤ}
    (hlim : Filter.limsup (fun n ↦ ((x (n + 1) : ℝ) / (x n : ℝ) ^ 2 : EReal)) atTop < 1) :
    ∃ β < (1 : ℝ), ∀ᶠ n in atTop, (x (n + 1) : ℝ) / (x n : ℝ) ^ 2 ≤ β := by
  set L := Filter.limsup (fun n ↦ ((x (n + 1) : ℝ) / (x n : ℝ) ^ 2 : EReal)) atTop
  set M := max L 0; have hM0 : (0 : EReal) ≤ M := le_max_right L 0
  have h01 : (0 : EReal) < 1 := (by exact_mod_cast (zero_lt_one : (0 : ℝ) < 1))
  have hM1 : M < (1 : EReal) := max_lt hlim h01
  have hM_bot : M ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hM0)
  have hM_top : M ≠ ⊤ := ne_of_lt (lt_trans hM1 (EReal.coe_lt_top 1))
  have hM_eq : (M.toReal : EReal) = M := EReal.coe_toReal hM_top hM_bot
  have hM_lt : M.toReal < 1 :=
    EReal.coe_lt_coe_iff.mp (by simpa [hM_eq] using hM1 : (M.toReal : EReal) < ((1 : ℝ) : EReal))
  refine ⟨(M.toReal + 1) / 2, by linarith, ?_⟩
  have hM_lt_mid : M < (((M.toReal + 1) / 2 : ℝ) : EReal) := by
    have : (M.toReal : EReal) < (((M.toReal + 1) / 2 : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by linarith)
    rwa [hM_eq] at this
  filter_upwards [Filter.eventually_lt_of_limsup_lt
    (lt_of_le_of_lt (le_max_left L 0) hM_lt_mid)] with n hn
  exact (EReal.coe_lt_coe_iff.mp hn).le
/-- **Theorem 2.10 (`\label{thm:Notc}`, `Filter.limsup` boundedness form)**. -/
theorem bddAbove_range_seqA_of_limsup_div_sq_lt_one {x : ℕ → ℤ} (hx : IsTrapSeq x)
    (hlim : Filter.limsup (fun n ↦ ((x (n + 1) : ℝ) / (x n : ℝ) ^ 2 : EReal)) atTop < 1) :
    BddAbove (Set.range (seqA x)) := by
  obtain ⟨β, hβ, hev⟩ := exists_eventually_div_sq_le_of_limsup_lt_one hlim
  exact bddAbove_range_seqA_of_eventually_div_sq_le hx hβ hev
/-- **Theorem 2.10 (`\label{thm:Notc}`, `Filter.limsup` non-criticality, lines 312 & 1206)**. -/
theorem not_tendsto_seqA_atTop_of_limsup_div_sq_lt_one {x : ℕ → ℤ} (hx : IsTrapSeq x)
    (hlim : Filter.limsup (fun n ↦ ((x (n + 1) : ℝ) / (x n : ℝ) ^ 2 : EReal)) atTop < 1) :
    ¬ Tendsto (seqA x) atTop atTop := by
  obtain ⟨β, hβ, hev⟩ := exists_eventually_div_sq_le_of_limsup_lt_one hlim
  exact not_tendsto_seqA_atTop_of_eventually_div_sq_le hx hβ hev
/-! ### 2. Theorem 2.11 (`\label{thm:Strongc}`), Remark 2.12, and Corollaries 2.13–2.14 -/
/-- General term $x_n \prod_{r=1}^{n-1} \frac{1}{1 + x_r}$ in Theorem 2.11. -/
noncomputable def strongCritTerm (x : ℕ → ℤ) (n : ℕ) : ℝ :=
  (x n : ℝ) * ∏ r ∈ Finset.Icc 1 (n - 1), (1 / (1 + (x r : ℝ)))
theorem strongCritTerm_def (x : ℕ → ℤ) (n : ℕ) :
    strongCritTerm x n = (x n : ℝ) * ∏ r ∈ Finset.Icc 1 (n - 1), (1 / (1 + (x r : ℝ))) := rfl
/-- For a trap sequence $x$ and $n \ge 1$, `strongCritTerm x n > 0`. -/
theorem IsTrapSeq.strongCritTerm_pos {x : ℕ → ℤ} (hx : IsTrapSeq x) {n : ℕ} (hn : 1 ≤ n) :
    0 < strongCritTerm x n := by
  rw [strongCritTerm_def]; refine mul_pos (hx.cast_pos hn) (Finset.prod_pos fun r hr ↦ ?_)
  have : (0 : ℝ) < 1 + (x r : ℝ) := (by linarith [hx.cast_pos (Finset.mem_Icc.mp hr).1])
  positivity
/-- For a trap sequence $x$ and $n \ge 1$, `strongCritTerm x n ≥ 0`. -/
theorem IsTrapSeq.strongCritTerm_nonneg {x : ℕ → ℤ} (hx : IsTrapSeq x) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ strongCritTerm x n := (hx.strongCritTerm_pos hn).le
/-- Factorial upper bound $\prod_{r=1}^m \frac{1}{1 + x_r} \le \frac{1}{(m + 1)!}$. -/
theorem prod_inv_one_add_le_inv_factorial_succ {x : ℕ → ℤ} (hx : IsTrapSeq x) (m : ℕ) :
    ∏ r ∈ Finset.Icc 1 m, (1 / (1 + (x r : ℝ))) ≤ 1 / (Nat.factorial (m + 1) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := (by ext; simp; omega)
    rw [hIcc, Finset.prod_insert (by simp)]
    have hxm : (m + 1 : ℝ) ≤ (x (m + 1) : ℝ) := (by exact_mod_cast hx.le_self (by omega))
    have hfac : 1 / (1 + (x (m + 1) : ℝ)) ≤ 1 / ((m + 2 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    have hprod_nonneg : (0 : ℝ) ≤ ∏ r ∈ Finset.Icc 1 m, (1 / (1 + (x r : ℝ))) :=
      Finset.prod_nonneg fun r hr ↦ by
        have : (0 : ℝ) < 1 + (x r : ℝ) := (by linarith [hx.cast_pos (Finset.mem_Icc.mp hr).1])
        positivity
    calc (1 / (1 + (x (m + 1) : ℝ))) * ∏ r ∈ Finset.Icc 1 m, (1 / (1 + (x r : ℝ)))
        ≤ (1 / ((m + 2 : ℕ) : ℝ)) * (1 / (Nat.factorial (m + 1) : ℝ)) :=
          mul_le_mul hfac ih hprod_nonneg (by positivity)
      _ = 1 / (Nat.factorial (m + 2) : ℝ) := by
          rw [one_div_mul_one_div, Nat.factorial_succ (m + 1)]; push_cast; ring
/-- **Remark 2.12 (line 324)**: $\prod_{r=1}^{n-1} \frac{1}{1+x_r} \le \frac{1}{(n-1)!}$. -/
theorem prod_inv_one_add_le_inv_factorial {x : ℕ → ℤ} (hx : IsTrapSeq x) (n : ℕ) :
    ∏ r ∈ Finset.Icc 1 (n - 1), (1 / (1 + (x r : ℝ))) ≤ 1 / (Nat.factorial (n - 1) : ℝ) :=
  le_trans (prod_inv_one_add_le_inv_factorial_succ hx (n - 1))
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.factorial_le (Nat.le_succ (n - 1))))
/-- Lower bound (line 1280) for $1 \le k < n$: $x_{k+1} \prod_{r=1}^k \frac{1}{1 + x_r} -
\frac{1}{k!} \le R_k^{(n)} (x_{k+1} - x_k)$. -/
theorem strongCritTerm_sub_inv_factorial_le {x : ℕ → ℤ} (hx : IsTrapSeq x) {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) : strongCritTerm x (k + 1) - 1 / (Nat.factorial k : ℝ) ≤
      tailR x n k * ((x (k + 1) : ℝ) - (x k : ℝ)) := by
  have hdiff : (0 : ℝ) ≤ (x (k + 1) : ℝ) - (x k : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast (hx.2 k hk).le)
  have hstep1 : ((x (k + 1) : ℝ) - (x k : ℝ)) * ∏ r ∈ Finset.Icc 1 k, (1 / (1 + (x r : ℝ))) ≤
        tailR x n k * ((x (k + 1) : ℝ) - (x k : ℝ)) := by
    rw [mul_comm ((x (k + 1) : ℝ) - (x k : ℝ))]
    exact mul_le_mul_of_nonneg_right (prod_inv_one_add_le_tailR hx hkn) hdiff
  refine le_trans ?_ hstep1; rw [sub_mul, strongCritTerm_def, Nat.add_sub_cancel]
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := (by ext; simp; omega)
  have hxk_term :
      (x k : ℝ) * ∏ r ∈ Finset.Icc 1 k, (1 / (1 + (x r : ℝ))) ≤ 1 / (Nat.factorial k : ℝ) := by
    rw [hIcc, Finset.prod_insert (by simp; omega), ← mul_assoc]
    have h1 : (x k : ℝ) * (1 / (1 + (x k : ℝ))) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith [hx.cast_pos hk])]; linarith
    have h2 : ∏ r ∈ Finset.Icc 1 (k - 1), (1 / (1 + (x r : ℝ))) ≤ 1 / (Nat.factorial k : ℝ) := by
      simpa [Nat.sub_add_cancel hk] using prod_inv_one_add_le_inv_factorial_succ hx (k - 1)
    have hprod_nonneg : (0 : ℝ) ≤ ∏ r ∈ Finset.Icc 1 (k - 1), (1 / (1 + (x r : ℝ))) :=
      Finset.prod_nonneg fun r hr ↦ by
        have : (0 : ℝ) < 1 + (x r : ℝ) := (by linarith [hx.cast_pos (Finset.mem_Icc.mp hr).1])
        positivity
    simpa only [one_mul] using mul_le_mul h1 h2 hprod_nonneg zero_le_one
  linarith
/-- Equivalence between non-summability of `strongCritTerm` and partial-sum divergence. -/
theorem not_summable_strongCritTerm_iff_tendsto_sum_atTop {x : ℕ → ℤ} (hx : IsTrapSeq x) :
    ¬ Summable (fun n ↦ strongCritTerm x (n + 1)) ↔
      Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, strongCritTerm x n) atTop atTop := by
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n ↦ hx.strongCritTerm_nonneg (by omega))]
  refine tendsto_congr fun N ↦ Finset.sum_bij (fun (i : ℕ) _ ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
  · intro i₁ _ i₂ _ h; omega
  · intro n hn; rw [Finset.mem_Icc] at hn; exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _; rfl
/-- **Theorem 2.11 (`\label{thm:Strongc}`, partial-sum divergence form, lines 318 & 1276)**. -/
theorem tendsto_seqA_atTop_of_tendsto_sum_strongCritTerm_atTop {x : ℕ → ℤ} (hx : IsTrapSeq x)
    (hdiv : Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, strongCritTerm x n) atTop atTop) :
    Tendsto (seqA x) atTop atTop := by
  rw [tendsto_seqA_atTop_iff_tendsto_sum_tailR_atTop hx]
  have hfac : Summable (fun k : ℕ ↦ 1 / (Nat.factorial k : ℝ)) := by
    simpa using Real.summable_pow_div_factorial 1
  set C := ∑' k : ℕ, (1 / (Nat.factorial k : ℝ)); rw [Filter.tendsto_atTop] at hdiv ⊢; intro b
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hdiv (b + strongCritTerm x 1 + C))
  rw [Filter.eventually_atTop]; refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hIcc_eq : ∑ k ∈ Finset.Icc 1 n, tailR x n k * ((x (k + 1) : ℝ) - (x k : ℝ)) =
        ∑ k ∈ Finset.Ico 1 n, tailR x n k * ((x (k + 1) : ℝ) - (x k : ℝ)) := by
    have hins : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := (by ext; simp; omega)
    rw [hins, Finset.sum_insert (by simp), tailR_self, zero_mul, zero_add]
  have hshift : ∑ k ∈ Finset.Ico 1 n, strongCritTerm x (k + 1) =
        (∑ m ∈ Finset.Icc 1 n, strongCritTerm x m) - strongCritTerm x 1 := by
    have hbij : ∑ k ∈ Finset.Ico 1 n, strongCritTerm x (k + 1) =
        ∑ m ∈ Finset.Icc 2 n, strongCritTerm x m := by
      refine Finset.sum_bij (fun (k : ℕ) _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega
      · intro k₁ _ k₂ _ h; omega
      · intro m hm; rw [Finset.mem_Icc] at hm
        exact ⟨m - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _; rfl
    have hins : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := (by ext; simp; omega)
    rw [hbij, hins, Finset.sum_insert (by simp)]; ring
  have hfac_sum : ∑ k ∈ Finset.Ico 1 n, (1 / (Nat.factorial k : ℝ)) ≤ C :=
    hfac.sum_le_tsum (Finset.Ico 1 n) (fun k _ ↦ by positivity)
  have hlow : (∑ k ∈ Finset.Ico 1 n, strongCritTerm x (k + 1)) -
          ∑ k ∈ Finset.Ico 1 n, (1 / (Nat.factorial k : ℝ)) ≤
        ∑ k ∈ Finset.Ico 1 n, tailR x n k * ((x (k + 1) : ℝ) - (x k : ℝ)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun k hk ↦
      strongCritTerm_sub_inv_factorial_le hx (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
  linarith [hN₀ n (le_of_max_le_left hn)]
/-- **Theorem 2.11 (`\label{thm:Strongc}`, non-summability form, line 318)**. -/
theorem tendsto_seqA_atTop_of_not_summable_strongCritTerm {x : ℕ → ℤ} (hx : IsTrapSeq x)
    (hns : ¬ Summable (fun n ↦ strongCritTerm x (n + 1))) : Tendsto (seqA x) atTop atTop :=
  tendsto_seqA_atTop_of_tendsto_sum_strongCritTerm_atTop hx
    ((not_summable_strongCritTerm_iff_tendsto_sum_atTop hx).mp hns)
/-- **Remark 2.12 (convergence for exponential sequences, line 324)**. -/
theorem summable_strongCritTerm_of_le_pow {x : ℕ → ℤ} (hx : IsTrapSeq x) {ρ : ℝ}
    (h : ∀ k ≥ 1, (x k : ℝ) ≤ ρ ^ k) : Summable (fun n ↦ strongCritTerm x (n + 1)) := by
  have hfac : Summable (fun n : ℕ ↦ ρ ^ (n + 1) / (Nat.factorial n : ℝ)) := by
    refine ((Real.summable_pow_div_factorial ρ).mul_left ρ).congr fun n ↦ ?_
    rw [pow_succ', mul_div_assoc]
  refine Summable.of_nonneg_of_le (fun n ↦ hx.strongCritTerm_nonneg (by omega)) (fun n ↦ ?_) hfac
  rw [strongCritTerm_def, Nat.add_sub_cancel]
  have hprod_nonneg : (0 : ℝ) ≤ ∏ r ∈ Finset.Icc 1 n, (1 / (1 + (x r : ℝ))) :=
    Finset.prod_nonneg fun r hr ↦ by
      have : (0 : ℝ) < 1 + (x r : ℝ) := (by linarith [hx.cast_pos (Finset.mem_Icc.mp hr).1])
      positivity
  have h1 := h (n + 1) (by omega)
  have h2 : ∏ r ∈ Finset.Icc 1 n, (1 / (1 + (x r : ℝ))) ≤ 1 / (Nat.factorial n : ℝ) := by
    simpa using prod_inv_one_add_le_inv_factorial hx (n + 1)
  simpa only [mul_one_div] using
    mul_le_mul h1 h2 hprod_nonneg (le_trans (hx.cast_pos (by omega)).le h1)
/-- **Corollary 2.13 (`\label{cor:weakc}`, explicit lower ratio bound form, lines 326 & 1290)**.
-/
theorem tendsto_seqA_atTop_of_eventually_le_div_sq {x : ℕ → ℤ} (hx : IsTrapSeq x) {α : ℝ}
    (hα : 1 < α) (hev : ∀ᶠ n in atTop, α ≤ (x (n + 1) : ℝ) / (x n : ℝ) ^ 2) :
    Tendsto (seqA x) atTop atTop := by
  refine tendsto_seqA_atTop_of_not_summable_strongCritTerm hx ?_
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  set K := max (max N₀ 1) (Nat.ceil (1 / (α - 1)) + 1)
  have hK1 : 1 ≤ K := le_trans (le_max_right N₀ 1) (le_max_left _ _)
  have hstep : ∀ n ≥ K, strongCritTerm x n ≤ strongCritTerm x (n + 1) := by
    intro n hn; have hn1 : 1 ≤ n := le_trans hK1 hn
    have hxn_pos : (0 : ℝ) < (x n : ℝ) := hx.cast_pos hn1
    have hxn_ge : 1 ≤ (α - 1) * (x n : ℝ) := by
      have : Nat.ceil (1 / (α - 1)) ≤ n := (by omega)
      have hceil : 1 / (α - 1) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast this)
      have hle : (n : ℝ) ≤ (x n : ℝ) := (by exact_mod_cast hx.le_self hn1)
      linarith [(div_le_iff₀' (by linarith)).mp (le_trans hceil hle)]
    have hxn1 : α * (x n : ℝ) ^ 2 ≤ (x (n + 1) : ℝ) :=
      (le_div_iff₀ (by positivity)).mp (hN₀ n (by omega))
    have hbound : (x n : ℝ) * (1 + (x n : ℝ)) ≤ (x (n + 1) : ℝ) := (by nlinarith)
    rw [strongCritTerm_def, strongCritTerm_def, Nat.add_sub_cancel]
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := (by ext; simp; omega)
    rw [hIcc, Finset.prod_insert (by simp; omega), ← mul_assoc]
    have hprod_nonneg : (0 : ℝ) ≤ ∏ r ∈ Finset.Icc 1 (n - 1), (1 / (1 + (x r : ℝ))) :=
      Finset.prod_nonneg fun r hr ↦ by
        have : (0 : ℝ) < 1 + (x r : ℝ) := (by linarith [hx.cast_pos (Finset.mem_Icc.mp hr).1])
        positivity
    refine mul_le_mul_of_nonneg_right ?_ hprod_nonneg
    rw [mul_one_div, le_div_iff₀ (by linarith)]; exact hbound
  have hmono : ∀ m : ℕ, strongCritTerm x K ≤ strongCritTerm x (K + m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Nat.add_succ]; exact le_trans ih (hstep (K + m) (by omega))
  intro hsum; have hzero : Tendsto (fun m ↦ strongCritTerm x (K + m)) atTop (𝓝 0) := by
    refine (hsum.tendsto_atTop_zero.comp (tendsto_add_atTop_nat (K - 1))).congr fun m ↦ ?_
    dsimp; congr 1; omega
  linarith [ge_of_tendsto hzero (Filter.Eventually.of_forall hmono), hx.strongCritTerm_pos hK1]
/-- **Corollary 2.13 (`\label{cor:weakc}`, `Filter.liminf` form, line 326)**. -/
theorem tendsto_seqA_atTop_of_one_lt_liminf_div_sq {x : ℕ → ℤ} (hx : IsTrapSeq x)
    (hlim : (1 : EReal) <
      Filter.liminf (fun n ↦ ((x (n + 1) : ℝ) / (x n : ℝ) ^ 2 : EReal)) atTop) :
    Tendsto (seqA x) atTop atTop := by
  set L := Filter.liminf (fun n ↦ ((x (n + 1) : ℝ) / (x n : ℝ) ^ 2 : EReal)) atTop
  set M := min L 2; have h12 : (1 : EReal) < 2 := (by exact_mod_cast (one_lt_two : (1 : ℝ) < 2))
  have hM1 : (1 : EReal) < M := lt_min hlim h12; have hM2 : M ≤ (2 : EReal) := min_le_right L 2
  have hM_bot : M ≠ ⊥ := ne_of_gt (lt_trans (EReal.bot_lt_coe 1) hM1)
  have hM_top : M ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hM2 (EReal.coe_lt_top 2))
  have hM_eq : (M.toReal : EReal) = M := EReal.coe_toReal hM_top hM_bot
  have h1_lt : 1 < M.toReal :=
    EReal.coe_lt_coe_iff.mp (by simpa [hM_eq] using hM1 : ((1 : ℝ) : EReal) < (M.toReal : EReal))
  set α := (1 + M.toReal) / 2; have hα : 1 < α := (by dsimp [α]; linarith)
  have hα_lt_M : (α : EReal) < M := by
    have : (α : EReal) < (M.toReal : EReal) := EReal.coe_lt_coe_iff.mpr (by dsimp [α]; linarith)
    rwa [hM_eq] at this
  refine tendsto_seqA_atTop_of_eventually_le_div_sq hx hα ?_
  filter_upwards [Filter.eventually_lt_of_lt_liminf
    (lt_of_lt_of_le hα_lt_M (min_le_left L 2))] with n hn
  exact (EReal.coe_lt_coe_iff.mp hn).le
/-- Telescoping product identity $(a - 1) \prod_{r=0}^{k-1} (1 + a^{2^r}) = a^{2^k} - 1$. -/
theorem prod_one_add_pow_two_pow (a : ℝ) (k : ℕ) :
    (a - 1) * (∏ r ∈ Finset.range k, (1 + a ^ (2 ^ r))) = a ^ (2 ^ k) - 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, ← mul_assoc, ih, pow_succ, pow_mul]; ring
/-- Quotient form $\prod_{r=0}^{k-1} (1 + a^{2^r}) = \frac{a^{2^k} - 1}{a - 1}$ for $a \ne 1$. -/
theorem prod_one_add_pow_two_pow_div {a : ℝ} (ha : a ≠ 1) (k : ℕ) :
    ∏ r ∈ Finset.range k, (1 + a ^ (2 ^ r)) = (a ^ (2 ^ k) - 1) / (a - 1) := by
  rw [eq_div_iff (sub_ne_zero.mpr ha), mul_comm]; exact prod_one_add_pow_two_pow a k
/-- Shifted quotient form $\prod_{r=1}^{k-1} (1 + a^{2^r}) = \frac{a^{2^k} - 1}{a^2 - 1}$. -/
theorem prod_Icc_one_add_pow_two_pow {a : ℝ} (ha : 1 < a) {k : ℕ} (hk : 1 ≤ k) :
    ∏ r ∈ Finset.Icc 1 (k - 1), (1 + a ^ (2 ^ r)) = (a ^ (2 ^ k) - 1) / (a ^ 2 - 1) := by
  have hrange : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := (by ext; simp; omega)
  have hprod := prod_one_add_pow_two_pow a k
  rw [hrange, Finset.prod_insert (by simp), pow_zero, pow_one, ← mul_assoc] at hprod
  rw [eq_div_iff (by nlinarith)]; linarith
/-- **Corollary 2.14 (`\label{Weakcthreshold}`, lines 330 & 1295–1333)**: If for every $a > 1$
there exists $k \ge 1$ such that $x_k > a^{2^k}$, then $a_n \to \infty$. -/
theorem tendsto_seqA_atTop_of_forall_exists_pow_two_pow_lt {x : ℕ → ℤ} (hx : IsTrapSeq x)
    (h : ∀ a > (1 : ℝ), ∃ k ≥ 1, a ^ (2 ^ k) < (x k : ℝ)) : Tendsto (seqA x) atTop atTop := by
  refine tendsto_seqA_atTop_of_not_summable_strongCritTerm hx ?_; intro hsum
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))
  set k₀ := N₀ + 1
  have hk₀_le : ∀ k ≥ k₀, (x k : ℝ) ≤ ∏ r ∈ Finset.Icc 1 (k - 1), (1 + (x r : ℝ)) := by
    intro k hk; have hlt : strongCritTerm x k < 1 := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hN₀ (k - 1) (by omega)
    rw [strongCritTerm_def] at hlt
    have hprod_pos : (0 : ℝ) < ∏ r ∈ Finset.Icc 1 (k - 1), (1 + (x r : ℝ)) :=
      Finset.prod_pos fun r hr ↦ by linarith [hx.cast_pos (Finset.mem_Icc.mp hr).1]
    have hinv : (∏ r ∈ Finset.Icc 1 (k - 1), (1 / (1 + (x r : ℝ)))) *
        (∏ r ∈ Finset.Icc 1 (k - 1), (1 + (x r : ℝ))) = 1 := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun r hr ↦
        one_div_mul_cancel (by linarith [hx.cast_pos (Finset.mem_Icc.mp hr).1])
    have hmul := mul_le_mul_of_nonneg_right hlt.le hprod_pos.le
    rw [mul_assoc, hinv, mul_one, one_mul] at hmul; exact hmul
  set a := max (2 : ℝ) (∑ r ∈ Finset.Ico 1 k₀, (x r : ℝ)); have ha2 : 2 ≤ a := le_max_left _ _
  have ha1 : 1 < a := (by linarith); have hall : ∀ k : ℕ, 1 ≤ k → (x k : ℝ) ≤ a ^ (2 ^ k) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; by_cases hlt : k < k₀
      · have hmem : k ∈ Finset.Ico 1 k₀ := Finset.mem_Ico.mpr ⟨hk, hlt⟩
        have hsum_le := Finset.single_le_sum
          (fun r hr ↦ (hx.cast_pos (Finset.mem_Ico.mp hr).1).le) hmem
        exact le_trans (le_trans hsum_le (le_max_right _ _))
          (le_self_pow₀ ha1.le (Nat.two_pow_pos k).ne')
      · calc (x k : ℝ)
            ≤ ∏ r ∈ Finset.Icc 1 (k - 1), (1 + (x r : ℝ)) := hk₀_le k (le_of_not_gt hlt)
          _ ≤ ∏ r ∈ Finset.Icc 1 (k - 1), (1 + a ^ (2 ^ r)) := by
              refine Finset.prod_le_prod₀ (fun r hr ↦ ?_) (fun r hr ↦ ?_)
              · linarith [hx.cast_pos (Finset.mem_Icc.mp hr).1]
              · rw [Finset.mem_Icc] at hr; linarith [ih r (by omega) hr.1]
          _ = (a ^ (2 ^ k) - 1) / (a ^ 2 - 1) := prod_Icc_one_add_pow_two_pow ha1 hk
          _ ≤ (a ^ (2 ^ k) - 1) / 1 := div_le_div_of_nonneg_left
              (sub_nonneg.mpr (one_le_pow₀ ha1.le)) zero_lt_one (by nlinarith)
          _ ≤ a ^ (2 ^ k) := by linarith
  obtain ⟨k, hk1, hgt⟩ := h a ha1; linarith [hall k hk1]
/-! ### 3. Examples 2.16–2.17, Remark 2.18, and Section 2.2 spacing counterexample -/
/-- **Example 2.16(1) (`\label{ex:noncritical}`, ratio limit, line 1265)**. -/
theorem tendsto_div_sq_zero_of_asymptotic_pow_lt_two {x : ℕ → ℤ} {a b : ℝ} (ha : 1 < a)
    (hb1 : 1 < b) (hb2 : b < 2)
    (hasymp : Tendsto (fun k : ℕ ↦ (x k : ℝ) / a ^ (b ^ k)) atTop (𝓝 1)) :
    Tendsto (fun k : ℕ ↦ (x (k + 1) : ℝ) / (x k : ℝ) ^ 2) atTop (𝓝 0) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha; have hquot : Tendsto (fun k : ℕ ↦
      ((x (k + 1) : ℝ) / a ^ (b ^ (k + 1))) / ((x k : ℝ) / a ^ (b ^ k)) ^ 2)
      atTop (𝓝 (1 / 1 ^ 2)) :=
    Filter.Tendsto.div (hasymp.comp (tendsto_add_atTop_nat 1)) (hasymp.pow 2) (by norm_num)
  have hpow : Tendsto (fun k : ℕ ↦ a ^ ((b - 2) * b ^ k)) atTop (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one a ha).comp
      (Filter.Tendsto.const_mul_atTop_of_neg (by linarith)
        (tendsto_pow_atTop_atTop_of_one_lt hb1))
  have hmul := hquot.mul hpow; rw [mul_zero] at hmul; refine hmul.congr fun k ↦ ?_
  have hpow_eq : a ^ (b ^ (k + 1)) / (a ^ (b ^ k)) ^ 2 = a ^ ((b - 2) * b ^ k) := by
    rw [← Real.rpow_natCast (a ^ (b ^ k)) 2, ← Real.rpow_mul ha0.le,
      ← Real.rpow_sub ha0, pow_succ]
    congr 1; push_cast; ring
  have hden1 : a ^ (b ^ (k + 1)) ≠ 0 := (Real.rpow_pos_of_pos ha0 _).ne'
  have hden2 : a ^ (b ^ k) ≠ 0 := (Real.rpow_pos_of_pos ha0 _).ne'
  rw [← hpow_eq]; field_simp [hden1, hden2]
/-- **Example 2.16(1) (`\label{ex:noncritical}`, non-criticality, line 348)**. -/
theorem not_tendsto_seqA_of_asymptotic_pow_lt_two {x : ℕ → ℤ} (hx : IsTrapSeq x) {a b : ℝ}
    (ha : 1 < a) (hb1 : 1 < b) (hb2 : b < 2)
    (hasymp : Tendsto (fun k : ℕ ↦ (x k : ℝ) / a ^ (b ^ k)) atTop (𝓝 1)) :
    BddAbove (Set.range (seqA x)) ∧ ¬ Tendsto (seqA x) atTop atTop := by
  have hlim := tendsto_div_sq_zero_of_asymptotic_pow_lt_two ha hb1 hb2 hasymp
  have hev : ∀ᶠ n in atTop, (x (n + 1) : ℝ) / (x n : ℝ) ^ 2 ≤ (1 / 2 : ℝ) := by
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    exact hn.le
  exact ⟨bddAbove_range_seqA_of_eventually_div_sq_le hx (by norm_num) hev,
    not_tendsto_seqA_atTop_of_eventually_div_sq_le hx (by norm_num) hev⟩
/-- **Examples 2.16(2) & 2.17(2) (ratio limit for $x_k \sim \lambda a^{2^k}$, line 1270)**. -/
theorem tendsto_div_sq_inv_of_asymptotic_mul_pow_two_pow {x : ℕ → ℤ} {a lam : ℝ} (ha : 0 < a)
    (hlam : lam ≠ 0) (hasymp : Tendsto (fun k : ℕ ↦ (x k : ℝ) / (lam * a ^ (2 ^ k))) atTop (𝓝 1)) :
    Tendsto (fun k : ℕ ↦ (x (k + 1) : ℝ) / (x k : ℝ) ^ 2) atTop (𝓝 (1 / lam)) := by
  have hquot : Tendsto (fun k : ℕ ↦
      (((x (k + 1) : ℝ) / (lam * a ^ (2 ^ (k + 1)))) /
        ((x k : ℝ) / (lam * a ^ (2 ^ k))) ^ 2) * (1 / lam))
      atTop (𝓝 ((1 / 1 ^ 2) * (1 / lam))) :=
    (Filter.Tendsto.div (hasymp.comp (tendsto_add_atTop_nat 1)) (hasymp.pow 2)
      (by norm_num)).mul tendsto_const_nhds
  have hnorm : ((1 : ℝ) / 1 ^ 2) * (1 / lam) = 1 / lam := (by ring)
  rw [hnorm] at hquot; refine hquot.congr fun k ↦ ?_
  have hpow : a ^ (2 ^ (k + 1)) = (a ^ (2 ^ k)) ^ 2 := (by rw [pow_succ, pow_mul])
  have ha1 : a ^ (2 ^ k) ≠ 0 := pow_ne_zero _ ha.ne'; rw [hpow]; field_simp [hlam, ha1]
/-- **Example 2.16(2) (`\label{ex:noncritical}`, non-criticality for $\lambda > 1$, line 350)**.
-/
theorem not_tendsto_seqA_of_asymptotic_mul_pow_two_pow_gt_one {x : ℕ → ℤ} (hx : IsTrapSeq x)
    {a lam : ℝ} (ha : 1 < a) (hlam : 1 < lam)
    (hasymp : Tendsto (fun k : ℕ ↦ (x k : ℝ) / (lam * a ^ (2 ^ k))) atTop (𝓝 1)) :
    BddAbove (Set.range (seqA x)) ∧ ¬ Tendsto (seqA x) atTop atTop := by
  have hlim := tendsto_div_sq_inv_of_asymptotic_mul_pow_two_pow
    (lt_trans zero_lt_one ha) (by linarith) hasymp
  set β := (1 / lam + 1) / 2; have hinv_lt : 1 / lam < 1 := (div_lt_one (by linarith)).mpr hlam
  have hβ : β < 1 := (by dsimp [β]; linarith); have hβ_gt : 1 / lam < β := (by dsimp [β]; linarith)
  have hev : ∀ᶠ n in atTop, (x (n + 1) : ℝ) / (x n : ℝ) ^ 2 ≤ β := by
    filter_upwards [hlim.eventually (gt_mem_nhds hβ_gt)] with n hn; exact hn.le
  exact ⟨bddAbove_range_seqA_of_eventually_div_sq_le hx hβ hev,
    not_tendsto_seqA_atTop_of_eventually_div_sq_le hx hβ hev⟩
private lemma eventually_pow_two_pow_lt_rpow_pow {a b d : ℝ} (ha : 1 < a) (hb : 2 < b)
    (hd : 0 < d) : ∀ᶠ k : ℕ in atTop, d ^ (2 ^ k) < a ^ (b ^ k) := by
  have ha_pos : 0 < a := lt_trans zero_lt_one ha; have hlog_a : 0 < Real.log a := Real.log_pos ha
  have hratio : 1 < b / 2 := (one_lt_div (by norm_num)).mpr hb
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hratio).eventually_gt_atTop
    (Real.log d / Real.log a)] with k hbk
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := (by positivity)
  have hdiv : Real.log d < (b / 2) ^ k * Real.log a := (div_lt_iff₀ hlog_a).mp hbk
  have hmul := mul_lt_mul_of_pos_left hdiv h2k_pos
  have hpow_div : (2 : ℝ) ^ k * ((b / 2) ^ k * Real.log a) = b ^ k * Real.log a := by
    rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by norm_num)]
  calc d ^ (2 ^ k)
      = Real.exp ((2 : ℝ) ^ k * Real.log d) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hd, mul_comm]; push_cast; rfl
    _ < Real.exp (b ^ k * Real.log a) := Real.exp_lt_exp.mpr (by linarith)
    _ = a ^ (b ^ k) := by rw [Real.rpow_def_of_pos ha_pos, mul_comm]
/-- **Example 2.17(1) (`\label{ex:critical}`, lower bound form, line 1342)**. -/
theorem tendsto_seqA_atTop_of_eventually_pow_gt_two_le {x : ℕ → ℤ} (hx : IsTrapSeq x) {a b : ℝ}
    (ha : 1 < a) (hb : 2 < b) (hev : ∀ᶠ k : ℕ in atTop, a ^ (b ^ k) ≤ (x k : ℝ)) :
    Tendsto (seqA x) atTop atTop := by
  refine tendsto_seqA_atTop_of_forall_exists_pow_two_pow_lt hx fun c hc ↦ ?_
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (hev.and (eventually_pow_two_pow_lt_rpow_pow ha hb (lt_trans zero_lt_one hc)))
  obtain ⟨hxk, hck⟩ := hK (max K 1) (le_max_left K 1)
  exact ⟨max K 1, le_max_right K 1, lt_of_lt_of_le hck hxk⟩
/-- **Example 2.17(1) (`\label{ex:critical}`, asymptotic form, line 358)**. -/
theorem tendsto_seqA_atTop_of_asymptotic_pow_gt_two {x : ℕ → ℤ} (hx : IsTrapSeq x) {a b : ℝ}
    (ha : 1 < a) (hb : 2 < b)
    (hasymp : Tendsto (fun k : ℕ ↦ (x k : ℝ) / a ^ (b ^ k)) atTop (𝓝 1)) :
    Tendsto (seqA x) atTop atTop := by
  refine tendsto_seqA_atTop_of_forall_exists_pow_two_pow_lt hx fun c hc ↦ ?_
  have ha_pos : 0 < a := lt_trans zero_lt_one ha; have hc_pos : 0 < c := lt_trans zero_lt_one hc
  have hev1 : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) ≤ (x k : ℝ) / a ^ (b ^ k) := by
    filter_upwards [hasymp.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hk
    exact hk.le
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (hev1.and (eventually_pow_two_pow_lt_rpow_pow ha hb (d := 2 * c) (by positivity)))
  set k := max K 1; obtain ⟨hxk, hpow_lt⟩ := hK k (le_max_left K 1)
  have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ (2 ^ k) := le_self_pow₀ (by norm_num) (Nat.two_pow_pos k).ne'
  have h2c : 2 * c ^ (2 ^ k) ≤ (2 * c) ^ (2 ^ k) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right h2_le (by positivity)
  have hxk_ge : (1 / 2 : ℝ) * a ^ (b ^ k) ≤ (x k : ℝ) :=
    (le_div_iff₀ (Real.rpow_pos_of_pos ha_pos _)).mp hxk
  exact ⟨k, le_max_right K 1, by linarith⟩
/-- **Example 2.17(2) (`\label{ex:critical}`, criticality for $\lambda < 1$, line 361)**. -/
theorem tendsto_seqA_atTop_of_asymptotic_mul_pow_two_pow_lt_one {x : ℕ → ℤ} (hx : IsTrapSeq x)
    {a lam : ℝ} (ha : 1 < a) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hasymp : Tendsto (fun k : ℕ ↦ (x k : ℝ) / (lam * a ^ (2 ^ k))) atTop (𝓝 1)) :
    Tendsto (seqA x) atTop atTop := by
  have hlim := tendsto_div_sq_inv_of_asymptotic_mul_pow_two_pow
    (lt_trans zero_lt_one ha) hlam0.ne' hasymp
  have h1_lt : 1 < 1 / lam := (one_lt_div hlam0).mpr hlam1; set α := (1 + 1 / lam) / 2
  have hα : 1 < α := (by dsimp [α]; linarith); have hα_lt : α < 1 / lam := (by dsimp [α]; linarith)
  have hev : ∀ᶠ n in atTop, α ≤ (x (n + 1) : ℝ) / (x n : ℝ) ^ 2 := by
    filter_upwards [hlim.eventually (lt_mem_nhds hα_lt)] with n hn; exact hn.le
  exact tendsto_seqA_atTop_of_eventually_le_div_sq hx hα hev
/-- Product upper bound $\prod_{r=1}^{n-1} (1 + x_r) \le \frac{a^{2^n}}{a^2 - 1}
e^{\sum_{r=0}^\infty |\varepsilon_r|}$ for $x_k = a^{2^k}(1 + \varepsilon_k)$ (Section 5.4, line
1368). -/
theorem prod_one_add_le_pow_two_pow_mul_exp {x : ℕ → ℤ} (hx : IsTrapSeq x) {a : ℝ} (ha : 1 < a)
    {ε : ℕ → ℝ} (hε : Summable (fun r ↦ |ε r|))
    (hxeq : ∀ k ≥ 1, (x k : ℝ) = a ^ (2 ^ k) * (1 + ε k)) {n : ℕ} (hn : 1 ≤ n) :
    ∏ r ∈ Finset.Icc 1 (n - 1), (1 + (x r : ℝ)) ≤
      (a ^ (2 ^ n) / (a ^ 2 - 1)) * Real.exp (∑' r : ℕ, |ε r|) := by
  have hterm : ∀ r ∈ Finset.Icc 1 (n - 1),
      1 + (x r : ℝ) ≤ (1 + a ^ (2 ^ r)) * Real.exp |ε r| := by
    intro r hr; rw [hxeq r (Finset.mem_Icc.mp hr).1]
    have ha_pos : 0 ≤ a ^ (2 ^ r) := (by positivity)
    have h1 : 1 + a ^ (2 ^ r) * (1 + ε r) ≤ (1 + a ^ (2 ^ r)) * (1 + |ε r|) := by
      have : ε r ≤ |ε r| := le_abs_self (ε r); have : 0 ≤ |ε r| := abs_nonneg (ε r); nlinarith
    exact le_trans h1
      (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp |ε r|]) (by positivity))
  calc ∏ r ∈ Finset.Icc 1 (n - 1), (1 + (x r : ℝ))
      ≤ ∏ r ∈ Finset.Icc 1 (n - 1), ((1 + a ^ (2 ^ r)) * Real.exp |ε r|) := by
        refine Finset.prod_le_prod₀ (fun r hr ↦ ?_) hterm
        linarith [hx.cast_pos (Finset.mem_Icc.mp hr).1]
    _ = ((a ^ (2 ^ n) - 1) / (a ^ 2 - 1)) * Real.exp (∑ r ∈ Finset.Icc 1 (n - 1), |ε r|) := by
        rw [Finset.prod_mul_distrib, Real.exp_sum, prod_Icc_one_add_pow_two_pow ha hn]
    _ ≤ (a ^ (2 ^ n) / (a ^ 2 - 1)) * Real.exp (∑' r : ℕ, |ε r|) := by
        have hden : 0 < a ^ 2 - 1 := (by nlinarith)
        have hsub : (a ^ (2 ^ n) - 1) / (a ^ 2 - 1) ≤ a ^ (2 ^ n) / (a ^ 2 - 1) :=
          div_le_div_of_nonneg_right (by linarith) hden.le
        have hexp : Real.exp (∑ r ∈ Finset.Icc 1 (n - 1), |ε r|) ≤ Real.exp (∑' r : ℕ, |ε r|) :=
          Real.exp_le_exp.mpr (hε.sum_le_tsum (Finset.Icc 1 (n - 1)) (fun r _ ↦ abs_nonneg _))
        have hnum_nonneg : 0 ≤ (a ^ (2 ^ n) - 1) / (a ^ 2 - 1) :=
          div_nonneg (sub_nonneg.mpr (one_le_pow₀ ha.le)) hden.le
        exact mul_le_mul hsub hexp (Real.exp_pos _).le (le_trans hnum_nonneg hsub)
/-- Lower bound $x_n \prod_{r=1}^{n-1} \frac{1}{1 + x_r} \ge (a^2 - 1)(1 + \varepsilon_n) e^{-\sum
|\varepsilon_r|}$ (Section 5.4, line 1373). -/
theorem le_strongCritTerm_of_eq_pow_two_pow_mul_one_add {x : ℕ → ℤ} (hx : IsTrapSeq x) {a : ℝ}
    (ha : 1 < a) {ε : ℕ → ℝ} (hε : Summable (fun r ↦ |ε r|))
    (hxeq : ∀ k ≥ 1, (x k : ℝ) = a ^ (2 ^ k) * (1 + ε k)) {n : ℕ} (hn : 1 ≤ n) :
    (a ^ 2 - 1) * (1 + ε n) * Real.exp (- ∑' r : ℕ, |ε r|) ≤ strongCritTerm x n := by
  have hprod_pos : (0 : ℝ) < ∏ r ∈ Finset.Icc 1 (n - 1), (1 + (x r : ℝ)) :=
    Finset.prod_pos fun r hr ↦ by linarith [hx.cast_pos (Finset.mem_Icc.mp hr).1]
  have hinv_le : 1 / ((a ^ (2 ^ n) / (a ^ 2 - 1)) * Real.exp (∑' r : ℕ, |ε r|)) ≤
        ∏ r ∈ Finset.Icc 1 (n - 1), (1 / (1 + (x r : ℝ))) := by
    have hinv_eq : ∏ r ∈ Finset.Icc 1 (n - 1), (1 / (1 + (x r : ℝ))) =
        1 / ∏ r ∈ Finset.Icc 1 (n - 1), (1 + (x r : ℝ)) := by simp
    rw [hinv_eq]
    exact one_div_le_one_div_of_le hprod_pos (prod_one_add_le_pow_two_pow_mul_exp hx ha hε hxeq hn)
  rw [strongCritTerm_def]
  calc (a ^ 2 - 1) * (1 + ε n) * Real.exp (- ∑' r : ℕ, |ε r|)
      = (x n : ℝ) * (1 / ((a ^ (2 ^ n) / (a ^ 2 - 1)) * Real.exp (∑' r : ℕ, |ε r|))) := by
        rw [hxeq n hn, Real.exp_neg]; have ha_pow : a ^ (2 ^ n) ≠ 0 := pow_ne_zero _ (by linarith)
        have ha2 : a ^ 2 - 1 ≠ 0 := (by nlinarith)
        have hexp : Real.exp (∑' r : ℕ, |ε r|) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [ha_pow, ha2, hexp]
    _ ≤ (x n : ℝ) * ∏ r ∈ Finset.Icc 1 (n - 1), (1 / (1 + (x r : ℝ))) :=
        mul_le_mul_of_nonneg_left hinv_le (hx.cast_pos hn).le
/-- **Example 2.17(3) (`\label{ex:critical}`, threshold $\lambda = 1$, lines 363 & 1351)**. -/
theorem tendsto_seqA_atTop_of_eq_pow_two_pow_mul_one_add {x : ℕ → ℤ} (hx : IsTrapSeq x) {a : ℝ}
    (ha : 1 < a) {ε : ℕ → ℝ} (hε : Summable (fun r ↦ |ε r|))
    (hxeq : ∀ k ≥ 1, (x k : ℝ) = a ^ (2 ^ k) * (1 + ε k)) : Tendsto (seqA x) atTop atTop := by
  refine tendsto_seqA_atTop_of_not_summable_strongCritTerm hx ?_; intro hsum
  have hε_zero : Tendsto (fun n ↦ ε (n + 1)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
      (hε.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1))
  have hlow_lim : Tendsto (fun n ↦ (a ^ 2 - 1) * (1 + ε (n + 1)) * Real.exp (- ∑' r : ℕ, |ε r|))
        atTop (𝓝 ((a ^ 2 - 1) * (1 + 0) * Real.exp (- ∑' r : ℕ, |ε r|))) :=
    ((tendsto_const_nhds.add hε_zero).const_mul (a ^ 2 - 1)).mul_const _
  rw [add_zero, mul_one] at hlow_lim; have hle : (a ^ 2 - 1) * Real.exp (- ∑' r : ℕ, |ε r|) ≤ 0 :=
    le_of_tendsto_of_tendsto hlow_lim hsum.tendsto_atTop_zero
      (Filter.Eventually.of_forall fun n ↦
        le_strongCritTerm_of_eq_pow_two_pow_mul_one_add hx ha hε hxeq (by omega))
  linarith [mul_pos (by nlinarith : (0 : ℝ) < a ^ 2 - 1) (Real.exp_pos (- ∑' r : ℕ, |ε r|))]
/-- **Remark 2.18 (closed-form solution of quadratic interval recurrence, lines 369–373)**. -/
theorem quadratic_recurrence_explicit {I : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hrec : ∀ k : ℕ, I (k + 1) = c * (I k) ^ 2) (k : ℕ) : I k = (1 / c) * (c * I 0) ^ (2 ^ k) := by
  induction k with
  | zero => simp [hc]
  | succ k ih => rw [hrec k, ih, mul_pow, ← pow_mul, ← pow_succ]; field_simp [hc]
/-- **Remark 2.18 (asymptotic equivalence $\sum_{j=1}^k I_j \sim I_k$, line 377)**. -/
theorem tendsto_sum_div_quadratic_recurrence_one {I : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hcI0 : 1 < c * I 0) (hrec : ∀ k : ℕ, I (k + 1) = c * (I k) ^ 2) :
    Tendsto (fun k : ℕ ↦ (∑ j ∈ Finset.Icc 1 k, I j) / I k) atTop (𝓝 1) := by
  set a := c * I 0; have ha1 : 1 < a := hcI0
  have hI : ∀ k : ℕ, I k = (1 / c) * a ^ (2 ^ k) := quadratic_recurrence_explicit hc.ne' hrec
  have hI_pos : ∀ k : ℕ, 0 < I k := fun k ↦ by
    rw [hI k]; exact mul_pos (one_div_pos.mpr hc) (pow_pos (lt_trans zero_lt_one ha1) _)
  have hrem_zero : Tendsto (fun k : ℕ ↦ (k : ℝ) / a ^ k) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 ha1
  have hsqueeze : Tendsto (fun k : ℕ ↦ (∑ j ∈ Finset.Ico 1 k, I j) / I k) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrem_zero ?_ ?_
    · exact Filter.Eventually.of_forall fun k ↦
        div_nonneg (Finset.sum_nonneg fun j _ ↦ (hI_pos j).le) (hI_pos k).le
    · rw [Filter.eventually_atTop]; refine ⟨1, fun k hk ↦ ?_⟩
      have hsum_le : ∑ j ∈ Finset.Ico 1 k, I j ≤ (k : ℝ) * ((1 / c) * a ^ (2 ^ (k - 1))) := by
        calc ∑ j ∈ Finset.Ico 1 k, I j
            ≤ ∑ _j ∈ Finset.Ico 1 k, ((1 / c) * a ^ (2 ^ (k - 1))) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              rw [hI j]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact pow_le_pow_right₀ ha1.le
                (Nat.pow_le_pow_right (by omega) (by have := (Finset.mem_Ico.mp hj).2; omega))
          _ = ((k - 1 : ℕ) : ℝ) * ((1 / c) * a ^ (2 ^ (k - 1))) := by simp
          _ ≤ (k : ℝ) * ((1 / c) * a ^ (2 ^ (k - 1))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) (by positivity)
      have hdiv_le : (∑ j ∈ Finset.Ico 1 k, I j) / I k ≤ (k : ℝ) / a ^ (2 ^ (k - 1)) := by
        rw [hI k]; have hpow_split : a ^ (2 ^ k) = a ^ (2 ^ (k - 1)) * a ^ (2 ^ (k - 1)) := by
          have : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_two]
          rw [this, pow_add]
        refine le_trans (div_le_div_of_nonneg_right hsum_le (by positivity)) (le_of_eq ?_)
        rw [hpow_split]; have hc_ne : c ≠ 0 := hc.ne'
        have ha_ne : a ^ (2 ^ (k - 1)) ≠ 0 := pow_ne_zero _ (by linarith)
        field_simp [hc_ne, ha_ne]
      have hk_le_pow : k ≤ 2 ^ (k - 1) := (by have := Nat.lt_two_pow_self (n := k - 1); omega)
      exact le_trans hdiv_le (div_le_div_of_nonneg_left (Nat.cast_nonneg k)
        (pow_pos (lt_trans zero_lt_one ha1) k) (pow_le_pow_right₀ ha1.le hk_le_pow))
  have h1 : Tendsto (fun k : ℕ ↦ 1 + (∑ j ∈ Finset.Ico 1 k, I j) / I k) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hsqueeze
  rw [add_zero] at h1; refine h1.congr' ?_
  rw [Filter.eventuallyEq_iff_exists_mem]; refine ⟨Set.Ici 1, Filter.mem_atTop 1, fun k hk ↦ ?_⟩
  rw [Set.mem_Ici] at hk; have hIcc : Finset.Icc 1 k = insert k (Finset.Ico 1 k) := by
    ext; simp; omega
  dsimp; rw [hIcc, Finset.sum_insert (by simp), add_div, div_self (hI_pos k).ne']
/-- Critical double-exponential trap sequence $x_k = 2^{2^k}$ (Section 2.2, lines 404–405). -/
def criticalDoubleExpSeq (k : ℕ) : ℤ := (2 : ℤ) ^ (2 ^ k)
/-- Non-critical double-exponential trap sequence $y_k = 2 \cdot 2^{2^k}$ (lines 404–405). -/
def noncriticalDoubleExpSeq (k : ℕ) : ℤ := 2 * (2 : ℤ) ^ (2 ^ k)
/-- `criticalDoubleExpSeq` ($x_k = 2^{2^k}$) is a valid trap sequence. -/
theorem isTrapSeq_criticalDoubleExpSeq : IsTrapSeq criticalDoubleExpSeq := by
  refine ⟨by decide, fun k _ ↦ ?_⟩; dsimp [criticalDoubleExpSeq]
  exact pow_lt_pow_right₀ (by decide : (1 : ℤ) < 2)
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k))
/-- `noncriticalDoubleExpSeq` ($y_k = 2 \cdot 2^{2^k}$) is a valid trap sequence. -/
theorem isTrapSeq_noncriticalDoubleExpSeq : IsTrapSeq noncriticalDoubleExpSeq := by
  refine ⟨by decide, fun k hk ↦ ?_⟩; dsimp [noncriticalDoubleExpSeq]
  exact mul_lt_mul_of_pos_left (isTrapSeq_criticalDoubleExpSeq.2 k hk) (by decide : (0 : ℤ) < 2)
/-- Every trap of `noncriticalDoubleExpSeq` is strictly twice as far as `criticalDoubleExpSeq`. -/
theorem noncriticalDoubleExpSeq_eq_two_mul (k : ℕ) :
    noncriticalDoubleExpSeq k = 2 * criticalDoubleExpSeq k := rfl
theorem criticalDoubleExpSeq_lt_noncriticalDoubleExpSeq {k : ℕ} (hk : 1 ≤ k) :
    criticalDoubleExpSeq k < noncriticalDoubleExpSeq k := by
  have hpos : 0 < criticalDoubleExpSeq k := isTrapSeq_criticalDoubleExpSeq.pos hk
  rw [noncriticalDoubleExpSeq_eq_two_mul]; omega
/-- The trap sequence $x_k = 2^{2^k}$ is critical ($a_n \to \infty$). -/
theorem tendsto_seqA_criticalDoubleExpSeq : Tendsto (seqA criticalDoubleExpSeq) atTop atTop := by
  refine tendsto_seqA_atTop_of_eq_pow_two_pow_mul_one_add isTrapSeq_criticalDoubleExpSeq
    (a := 2) one_lt_two (ε := fun _ ↦ 0) (by simp) (fun k _ ↦ ?_)
  simp [criticalDoubleExpSeq]
/-- The dilated trap sequence $y_k = 2 \cdot 2^{2^k}$ is non-critical ($a_n$ bounded above). -/
theorem not_tendsto_seqA_noncriticalDoubleExpSeq :
    BddAbove (Set.range (seqA noncriticalDoubleExpSeq)) ∧
      ¬ Tendsto (seqA noncriticalDoubleExpSeq) atTop atTop := by
  refine not_tendsto_seqA_of_asymptotic_mul_pow_two_pow_gt_one isTrapSeq_noncriticalDoubleExpSeq
    (a := 2) (lam := 2) one_lt_two one_lt_two ?_
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  refine h1.congr fun k ↦ ?_; dsimp [noncriticalDoubleExpSeq]; push_cast
  have hne : (2 : ℝ) * (2 : ℝ) ^ (2 ^ k) ≠ 0 := (by positivity); exact (div_self hne).symm
/-- **Section 2.2 spacing-monotonicity counterexample (lines 404–405)**: There exist trap
sequences $x, y : \mathbb{N} \to \mathbb{Z}$ with $y_k = 2 x_k > x_k$ for all $k \ge 1$ such that
$x$ is critical ($a_n(x) \to \infty$) whereas $y$ is non-critical ($(a_n(y))_{n \in \mathbb{N}}$
is bounded above and $a_n(y) \not\to \infty$). -/
theorem exists_trapSeq_two_mul_critical_and_noncritical : ∃ x y : ℕ → ℤ,
      IsTrapSeq x ∧ IsTrapSeq y ∧
        (∀ k : ℕ, y k = 2 * x k) ∧
        (∀ k ≥ 1, x k < y k) ∧
        Tendsto (seqA x) atTop atTop ∧
        BddAbove (Set.range (seqA y)) ∧
        ¬ Tendsto (seqA y) atTop atTop := ⟨criticalDoubleExpSeq, noncriticalDoubleExpSeq,
    isTrapSeq_criticalDoubleExpSeq, isTrapSeq_noncriticalDoubleExpSeq,
    noncriticalDoubleExpSeq_eq_two_mul,
    fun _ hk ↦ criticalDoubleExpSeq_lt_noncriticalDoubleExpSeq hk,
    tendsto_seqA_criticalDoubleExpSeq,
    not_tendsto_seqA_noncriticalDoubleExpSeq.1,
    not_tendsto_seqA_noncriticalDoubleExpSeq.2⟩
end Papers.arxiv_2509_03697
