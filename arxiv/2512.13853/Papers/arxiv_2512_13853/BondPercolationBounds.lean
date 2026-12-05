module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Finley Devlin, Jaron Sanders, "Dropout
   Neural Network Training Viewed from a Percolation Perspective", arXiv:2512.13853 (v3),
   https://arxiv.org/abs/2512.13853v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13853.BondPercolation

/-!
# Bond Percolation Scaling Regimes, Monotonicity Couplings, and Site–Bond Comparison

This module formalizes Propositions 3.6–3.7, Lemmas 3.9–3.10, and Section 3.3
(`\label{sec:3:connection}`, Lemma 3.11) of Finley Devlin and Jaron Sanders, *Dropout Neural
Network Training Viewed from a Percolation Perspective* (`arXiv:2512.13853v3`), together with
polynomial-logarithmic width specializations (`bondScaledWidth`).

## Main declarations

- `thetaBond_antitone_prob`: Lemma 3.9, proving via a monotone coupling of edge configurations
  that $\theta^{\mathrm{bond}}(p_1, W, L) \ge \theta^{\mathrm{bond}}(p_2, W, L)$ whenever
  $0 \le p_1 \le p_2 \le 1$.
- `thetaBond_mono_width`: Lemma 3.10, proving via width-embedding coupling that
  $\theta^{\mathrm{bond}}(p, W_1, L) \le \theta^{\mathrm{bond}}(p, W_2, L)$ whenever $W_1 \le W_2$.
- `Papers.arxiv_2512_13853.thetaBond_le_thetaSite_pow`,
  `thetaBond_le_one_sub_pow_sq_pow`: Lemma 3.11, proving via explicit coupling between bond and
  site percolation
  that $\theta^{\mathrm{bond}}(p, W, L) \le \theta^{\mathrm{site}}(p^W, W, L) = (1 - p^{W^2})^L$.
- `Papers.arxiv_2512_13853.tendsto_thetaBond_one_of_omega_sqrt_log`,
  `Papers.arxiv_2512_13853.bondCritThreshold_eq_one_of_omega_sqrt_log`,
  `Papers.arxiv_2512_13853.tendsto_thetaBond_zero_of_isLittleO_sqrt_log`,
  `bondCritThreshold_eq_zero_of_isLittleO_sqrt_log`: Proposition 3.6, establishing the
  noncritical scalings
  $W(n) = \omega(\sqrt{\log n})$ ($p_c = 1$) and $W(n) = o(\sqrt{\log n})$ ($p_c = 0$).
- `Papers.arxiv_2512_13853.tendsto_thetaBond_one_of_tendsto_div_sqrt_log_lt`,
  `Papers.arxiv_2512_13853.tendsto_thetaBond_zero_of_tendsto_div_sqrt_log_gt`,
  `bondCritThreshold_mem_Icc_of_tendsto_div_sqrt_log`: Proposition 3.7, establishing under
  $W(n)/\sqrt{\log n} \to \sqrt{c}$
  ($c > 0$) that $\theta_n^{\mathrm{bond}}(p) \to 1$ for $p < e^{-4/c}$,
  $\theta_n^{\mathrm{bond}}(p) \to 0$ for $p > e^{-1/c}$, and
  $p_c \in [\exp(-4/c), \exp(-1/c)]$.
- `Papers.arxiv_2512_13853.bondScaledWidth` and its polynomial-logarithmic specializations
  (`tendsto_thetaBond_one_of_one_lt_tau`, `bondCritThreshold_eq_one_of_one_lt_tau`,
  `tendsto_thetaBond_one_of_tau_eq_one_of_lt`, `tendsto_thetaBond_zero_of_tau_eq_half_of_gt`,
  `tendsto_thetaBond_zero_of_tau_lt_half`, `bondCritThreshold_eq_zero_of_tau_lt_half`,
  `tendsto_thetaBond_one_of_omega_log_rpow`, `tendsto_thetaBond_zero_of_isBigO_log_rpow`).

## Source correspondence

- `percolation_theory.tex` (lines 132–219):
  `\label{prop:3:bond:2:trivial}`, `\label{lemma:3:connection}`.
- `remaining_proofs.tex` (lines 215–428):
  proofs of `\label{prop:3:bond:2:trivial}` (lines 215–248), `\label{prop:3:bond:2:critical}`
  (lines 250–281), `\label{lemma:3:bond:monotonic_p}` (lines 283–346),
  `\label{lemma:3:bond:monotonic_w}` (lines 348–370), and `\label{lemma:3:connection}`
  (lines 372–428).

## Formalization notes

- **`percolation_theory.tex:153-154` (`\label{prop:3:bond:2:critical}`, Proposition 3.7(i)–(ii))
  and `remaining_proofs.tex:224,239,275`**: The source prints $\theta_n^{\mathrm{site}}(p)$
  instead of the intended $\theta_n^{\mathrm{bond}}(p)$ (when $W(n)/\sqrt{\log n} \to \sqrt{c}$,
  $W(n) = o(\log n)$ forces $\theta_n^{\mathrm{site}}(p) \to 0$ for all $p \in (0, 1)$, so the
  literal $\theta_n^{\mathrm{site}}(p) \to 1$ statement in Proposition 3.7(i) fails). Formalized
  here under the intended $\theta_n^{\mathrm{bond}}$ (see `README.md` `## Formalization Notes`
  and `Errata.lean`).
-/

public section

namespace Papers.arxiv_2512_13853

open scoped BigOperators
open Filter Asymptotics

/-! ### Section 3.2: Monotonicity Couplings (Lemmas 3.9 & 3.10) -/

/-- For $0 \le p_1 \le p_2 \le 1$ and $W, L \in \mathbb{N}$, the bond percolation function is
antitone (non-increasing) in $p$:
$\theta^{\mathrm{bond}}(p_2, W, L) \le \theta^{\mathrm{bond}}(p_1, W, L)$. -/
theorem thetaBond_antitone_prob {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hLe : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1)
    (W L : ℕ) :
    thetaBond p₂ W L ≤ thetaBond p₁ W L := by
  classical
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · simp
  · rcases eq_or_lt_of_le (hp₁.trans hLe) with rfl | hp₂Pos
    · have hp₁0 : p₁ = 0 := le_antisymm hLe hp₁
      subst hp₁0
      exact le_rfl
    · let q : ℝ := p₁ / p₂
      have hqNonneg : 0 ≤ q := div_nonneg hp₁ hp₂Pos.le
      have hqLe1 : q ≤ 1 := (div_le_one hp₂Pos).mpr hLe
      have hWeight : ∀ cfg₁ : BondConfig W L,
          bondProbWeight p₁ W L cfg₁ =
            ∑ cfg₂ : BondConfig W L,
              if (∀ ℓ i j, cfg₂ ℓ i j = true → cfg₁ ℓ i j = true) then
                bondProbWeight p₂ W L cfg₂ *
                  ∏ ℓ : Fin (L + 1), ∏ i : Fin W, ∏ j : Fin W,
                    if cfg₂ ℓ i j then 1 else if cfg₁ ℓ i j then (1 - q) else q
              else 0 := by
        intro cfg₁
        have hFactorProd :
            (∑ cfg₂ : BondConfig W L,
              if (∀ ℓ i j, cfg₂ ℓ i j = true → cfg₁ ℓ i j = true) then
                bondProbWeight p₂ W L cfg₂ *
                  ∏ ℓ : Fin (L + 1), ∏ i : Fin W, ∏ j : Fin W,
                    if cfg₂ ℓ i j then 1 else if cfg₁ ℓ i j then (1 - q) else q
              else 0) =
            ∑ cfg₂ : BondConfig W L,
              ∏ ℓ : Fin (L + 1), ∏ i : Fin W, ∏ j : Fin W,
                if cfg₂ ℓ i j then (if cfg₁ ℓ i j then 1 - p₂ else 0)
                else (p₂ * (if cfg₁ ℓ i j then (1 - q) else q)) := by
          refine Finset.sum_congr rfl fun cfg₂ _ ↦ ?_
          split_ifs with hSub
          · simp only [bondProbWeight_def, bondLayerProbWeight_def]
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            cases h2 : cfg₂ ℓ i j
            · simp
            · simp [hSub ℓ i j h2]
          · push Not at hSub
            rcases hSub with ⟨ℓ₀, i₀, j₀, h2, h1⟩
            have hNot1 : cfg₁ ℓ₀ i₀ j₀ = false := Bool.eq_false_iff.mpr h1
            symm
            refine Finset.prod_eq_zero (Finset.mem_univ ℓ₀) ?_
            refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
            refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
            simp [h2, hNot1]
        rw [hFactorProd]
        rw [← Fintype.prod_sum (fun (ℓ : Fin (L + 1)) (layer : Fin W → Fin W → Bool) ↦
          ∏ i : Fin W, ∏ j : Fin W,
            if layer i j then (if cfg₁ ℓ i j then 1 - p₂ else 0)
            else (p₂ * (if cfg₁ ℓ i j then (1 - q) else q)))]
        simp only [bondProbWeight_def, bondLayerProbWeight_def]
        refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
        rw [← Fintype.prod_sum (fun (i : Fin W) (row : Fin W → Bool) ↦
          ∏ j : Fin W,
            if row j then (if cfg₁ ℓ i j then 1 - p₂ else 0)
            else (p₂ * (if cfg₁ ℓ i j then (1 - q) else q)))]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Fintype.prod_sum (fun (j : Fin W) (b : Bool) ↦
          if b then (if cfg₁ ℓ i j then 1 - p₂ else 0)
          else (p₂ * (if cfg₁ ℓ i j then (1 - q) else q)))]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hMul : p₂ * q = p₁ := mul_div_cancel₀ p₁ hp₂Pos.ne'
        cases cfg₁ ℓ i j
        · simp [hMul]
        · simp
          linarith
      have hCondNorm : ∀ cfg₂ : BondConfig W L,
          (∑ cfg₁ : BondConfig W L,
            if (∀ ℓ i j, cfg₂ ℓ i j = true → cfg₁ ℓ i j = true) then
              ∏ ℓ : Fin (L + 1), ∏ i : Fin W, ∏ j : Fin W,
                if cfg₂ ℓ i j then 1 else if cfg₁ ℓ i j then (1 - q) else q
            else 0) = 1 := by
        intro cfg₂
        have hRewrite :
            (∑ cfg₁ : BondConfig W L,
              if (∀ ℓ i j, cfg₂ ℓ i j = true → cfg₁ ℓ i j = true) then
                ∏ ℓ : Fin (L + 1), ∏ i : Fin W, ∏ j : Fin W,
                  if cfg₂ ℓ i j then 1 else if cfg₁ ℓ i j then (1 - q) else q
              else 0) =
            ∑ cfg₁ : BondConfig W L,
              ∏ ℓ : Fin (L + 1), ∏ i : Fin W, ∏ j : Fin W,
                if cfg₂ ℓ i j then (if cfg₁ ℓ i j then 1 else 0)
                else (if cfg₁ ℓ i j then 1 - q else q) := by
          refine Finset.sum_congr rfl fun cfg₁ _ ↦ ?_
          split_ifs with hSub
          · refine Finset.prod_congr rfl fun ℓ _ ↦ Finset.prod_congr rfl fun i _ ↦
              Finset.prod_congr rfl fun j _ ↦ ?_
            cases h2 : cfg₂ ℓ i j
            · simp
            · simp [hSub ℓ i j h2]
          · push Not at hSub
            rcases hSub with ⟨ℓ₀, i₀, j₀, h2, h1⟩
            have hNot1 : cfg₁ ℓ₀ i₀ j₀ = false := Bool.eq_false_iff.mpr h1
            symm
            refine Finset.prod_eq_zero (Finset.mem_univ ℓ₀) ?_
            refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
            refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
            simp [h2, hNot1]
        rw [hRewrite, ← Fintype.prod_sum (fun (ℓ : Fin (L + 1)) (layer : Fin W → Fin W → Bool) ↦
          ∏ i : Fin W, ∏ j : Fin W,
            if cfg₂ ℓ i j then (if layer i j then 1 else 0)
            else (if layer i j then 1 - q else q))]
        refine Finset.prod_eq_one fun ℓ _ ↦ ?_
        rw [← Fintype.prod_sum (fun (i : Fin W) (row : Fin W → Bool) ↦
          ∏ j : Fin W,
            if cfg₂ ℓ i j then (if row j then 1 else 0)
            else (if row j then 1 - q else q))]
        refine Finset.prod_eq_one fun i _ ↦ ?_
        rw [← Fintype.prod_sum (fun (j : Fin W) (b : Bool) ↦
          if cfg₂ ℓ i j then (if b then 1 else 0) else (if b then 1 - q else q))]
        refine Finset.prod_eq_one fun j _ ↦ ?_
        cases cfg₂ ℓ i j <;> simp
      have hReachMono : ∀ (cfg₁ cfg₂ : BondConfig W L),
          (∀ ℓ i j, cfg₂ ℓ i j = true → cfg₁ ℓ i j = true) →
          ∀ ℓ : Fin (L + 2), bondReachableAt cfg₂ ℓ ⊆ bondReachableAt cfg₁ ℓ := by
        intro cfg₁ cfg₂ hSub
        refine Fin.induction (by simp) fun ℓ ih ↦ ?_
        rw [bondReachableAt_succ, bondReachableAt_succ]
        exact (bondStepReachable_mono_set ih (cfg₂ ℓ)).trans
          (bondStepReachable_mono_layer (bondReachableAt cfg₁ ℓ.castSucc) (hSub ℓ))
      have hConnMono : ∀ (cfg₁ cfg₂ : BondConfig W L),
          (∀ ℓ i j, cfg₂ ℓ i j = true → cfg₁ ℓ i j = true) →
          (bondConnectedOutputs cfg₂).Nonempty →
          (bondConnectedOutputs cfg₁).Nonempty := by
        intro cfg₁ cfg₂ hSub hConn₂
        rw [bondConnectedOutputs_def] at hConn₂ ⊢
        exact hConn₂.mono (hReachMono cfg₁ cfg₂ hSub (Fin.last (L + 1)))
      let innerSum : BondConfig W L → ℝ := fun cfg₂ ↦
        (if (bondConnectedOutputs cfg₂).Nonempty then bondProbWeight p₂ W L cfg₂ else 0)
      rw [thetaBond_def, thetaBond_def]
      calc
        ∑ cfg₂ : BondConfig W L, innerSum cfg₂
          = ∑ cfg₂ : BondConfig W L,
              innerSum cfg₂ *
                (∑ cfg₁ : BondConfig W L,
                  if (∀ ℓ i j, cfg₂ ℓ i j = true → cfg₁ ℓ i j = true) then
                    ∏ ℓ : Fin (L + 1), ∏ i : Fin W, ∏ j : Fin W,
                      if cfg₂ ℓ i j then 1 else if cfg₁ ℓ i j then (1 - q) else q
                  else 0) := by
              refine Finset.sum_congr rfl fun cfg₂ _ ↦ ?_
              rw [hCondNorm cfg₂, mul_one]
        _ = ∑ cfg₂ : BondConfig W L, ∑ cfg₁ : BondConfig W L,
              if (bondConnectedOutputs cfg₂).Nonempty ∧
                  (∀ ℓ i j, cfg₂ ℓ i j = true → cfg₁ ℓ i j = true) then
                bondProbWeight p₂ W L cfg₂ *
                  ∏ ℓ : Fin (L + 1), ∏ i : Fin W, ∏ j : Fin W,
                    if cfg₂ ℓ i j then 1 else if cfg₁ ℓ i j then (1 - q) else q
              else 0 := by
              refine Finset.sum_congr rfl fun cfg₂ _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun cfg₁ _ ↦ ?_
              dsimp only [innerSum]
              split_ifs <;> simp_all
        _ ≤ ∑ cfg₂ : BondConfig W L, ∑ cfg₁ : BondConfig W L,
              if (bondConnectedOutputs cfg₁).Nonempty ∧
                  (∀ ℓ i j, cfg₂ ℓ i j = true → cfg₁ ℓ i j = true) then
                bondProbWeight p₂ W L cfg₂ *
                  ∏ ℓ : Fin (L + 1), ∏ i : Fin W, ∏ j : Fin W,
                    if cfg₂ ℓ i j then 1 else if cfg₁ ℓ i j then (1 - q) else q
              else 0 := by
              refine Finset.sum_le_sum fun cfg₂ _ ↦ Finset.sum_le_sum fun cfg₁ _ ↦ ?_
              have hProdNonneg :
                  0 ≤ bondProbWeight p₂ W L cfg₂ *
                    ∏ ℓ : Fin (L + 1), ∏ i : Fin W, ∏ j : Fin W,
                      if cfg₂ ℓ i j then 1 else if cfg₁ ℓ i j then (1 - q) else q := by
                refine mul_nonneg (bondProbWeight_nonneg hp₂Pos.le hp₂ W L cfg₂) ?_
                refine Finset.prod_nonneg fun ℓ _ ↦ Finset.prod_nonneg fun i _ ↦
                  Finset.prod_nonneg fun j _ ↦ ?_
                split_ifs <;> linarith
              by_cases hSub : ∀ ℓ i j, cfg₂ ℓ i j = true → cfg₁ ℓ i j = true
              · by_cases hC₂ : (bondConnectedOutputs cfg₂).Nonempty
                · have hC₁ : (bondConnectedOutputs cfg₁).Nonempty := hConnMono cfg₁ cfg₂ hSub hC₂
                  simp [hC₂, hC₁]
                · by_cases hC₁ : (bondConnectedOutputs cfg₁).Nonempty
                  · rw [ite_eq_right_iff.mpr (fun h ↦ (hC₂ h.1).elim),
                      ite_eq_left_iff.mpr (fun h ↦ (h ⟨hC₁, hSub⟩).elim)]
                    exact hProdNonneg
                  · simp [hC₂, hC₁]
              · simp [hSub]
        _ = ∑ cfg₁ : BondConfig W L,
              if (bondConnectedOutputs cfg₁).Nonempty then bondProbWeight p₁ W L cfg₁ else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun cfg₁ _ ↦ ?_
              by_cases hC₁ : (bondConnectedOutputs cfg₁).Nonempty
              · rw [ite_eq_left_iff.mpr (fun h ↦ (h hC₁).elim), hWeight cfg₁]
                refine Finset.sum_congr rfl fun cfg₂ _ ↦ ?_
                simp [hC₁]
              · rw [ite_eq_right_iff.mpr (fun h ↦ (hC₁ h).elim)]
                refine Finset.sum_eq_zero fun cfg₂ _ ↦ ?_
                simp [hC₁]

/-- For $p \in [0, 1]$, $L \in \mathbb{N}$, and $W_1 \le W_2$, the bond percolation function is
monotone (non-decreasing) in width $W$:
$\theta^{\mathrm{bond}}(p, W_1, L) \le \theta^{\mathrm{bond}}(p, W_2, L)$. -/
theorem thetaBond_mono_width {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {W₁ W₂ : ℕ}
    (hW : W₁ ≤ W₂) (L : ℕ) :
    thetaBond p W₁ L ≤ thetaBond p W₂ L := by
  classical
  let castW : Fin W₁ → Fin W₂ := Fin.castLE hW
  let proj : BondConfig W₂ L → BondConfig W₁ L := fun cfg₂ ℓ i j ↦ cfg₂ ℓ (castW i) (castW j)
  have hReachMono : ∀ (cfg₂ : BondConfig W₂ L) (ℓ : Fin (L + 2)) (j : Fin W₁),
      j ∈ bondReachableAt (proj cfg₂) ℓ → castW j ∈ bondReachableAt cfg₂ ℓ := by
    intro cfg₂
    refine Fin.induction ?_ ?_
    · intro j _
      simp
    · intro ℓ ih j hj
      rw [bondReachableAt_succ, mem_bondStepReachable] at hj ⊢
      rcases hj with ⟨i, hi, hEdge⟩
      exact ⟨castW i, ih i hi, hEdge⟩
  have hConnMono : ∀ cfg₂ : BondConfig W₂ L,
      (bondConnectedOutputs (proj cfg₂)).Nonempty → (bondConnectedOutputs cfg₂).Nonempty := by
    intro cfg₂ hConn₁
    rcases hConn₁ with ⟨j, hj⟩
    rw [bondConnectedOutputs_def] at hj ⊢
    exact ⟨castW j, hReachMono cfg₂ (Fin.last (L + 1)) j hj⟩
  let edgeWeight (b : Bool) : ℝ := if b then 1 - p else p
  have hFiberSum : ∀ cfg₁ : BondConfig W₁ L,
      (∑ cfg₂ : BondConfig W₂ L,
        if proj cfg₂ = cfg₁ then bondProbWeight p W₂ L cfg₂ else 0) =
      bondProbWeight p W₁ L cfg₁ := by
    intro cfg₁
    have hProjIff : ∀ cfg₂ : BondConfig W₂ L,
        proj cfg₂ = cfg₁ ↔
          ∀ (ℓ : Fin (L + 1)) (i₂ j₂ : Fin W₂),
            ∀ (hi : i₂.val < W₁) (hj : j₂.val < W₁),
              cfg₂ ℓ i₂ j₂ = cfg₁ ℓ ⟨i₂.val, hi⟩ ⟨j₂.val, hj⟩ := by
      intro cfg₂
      constructor
      · intro hEq ℓ i₂ j₂ hi hj
        have h := congrArg (fun c : BondConfig W₁ L ↦ c ℓ ⟨i₂.val, hi⟩ ⟨j₂.val, hj⟩) hEq
        simpa [proj, castW] using h
      · intro hAll
        ext ℓ i j
        simpa [proj, castW] using hAll ℓ (castW i) (castW j) i.isLt j.isLt
    let cellWeight (ℓ : Fin (L + 1)) (i₂ j₂ : Fin W₂) (b : Bool) : ℝ :=
      if hi : i₂.val < W₁ then
        if hj : j₂.val < W₁ then
          if b = cfg₁ ℓ ⟨i₂.val, hi⟩ ⟨j₂.val, hj⟩ then edgeWeight b else 0
        else edgeWeight b
      else edgeWeight b
    have hRewrite :
        (∑ cfg₂ : BondConfig W₂ L,
          if proj cfg₂ = cfg₁ then bondProbWeight p W₂ L cfg₂ else 0) =
        ∑ cfg₂ : BondConfig W₂ L,
          ∏ ℓ : Fin (L + 1), ∏ i₂ : Fin W₂, ∏ j₂ : Fin W₂,
            cellWeight ℓ i₂ j₂ (cfg₂ ℓ i₂ j₂) := by
      refine Finset.sum_congr rfl fun cfg₂ _ ↦ ?_
      rw [if_ctx_congr (hProjIff cfg₂) (fun _ ↦ rfl) (fun _ ↦ rfl)]
      split_ifs with hAll
      · simp only [bondProbWeight_def, bondLayerProbWeight_def]
        refine Finset.prod_congr rfl fun ℓ _ ↦ Finset.prod_congr rfl fun i₂ _ ↦
          Finset.prod_congr rfl fun j₂ _ ↦ ?_
        dsimp only [cellWeight]
        by_cases hi : i₂.val < W₁
        · by_cases hj : j₂.val < W₁
          · simp [hi, hj, hAll ℓ i₂ j₂ hi hj, edgeWeight]
          · simp [hi, hj, edgeWeight]
        · simp [hi, edgeWeight]
      · push Not at hAll
        rcases hAll with ⟨ℓ₀, i₀, j₀, hi₀, hj₀, hNe⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ ℓ₀) ?_
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        dsimp only [cellWeight]
        simp [hi₀, hj₀, hNe]
    rw [hRewrite]
    rw [← Fintype.prod_sum (fun (ℓ : Fin (L + 1)) (layer : Fin W₂ → Fin W₂ → Bool) ↦
      ∏ i₂ : Fin W₂, ∏ j₂ : Fin W₂, cellWeight ℓ i₂ j₂ (layer i₂ j₂))]
    simp only [bondProbWeight_def, bondLayerProbWeight_def]
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    rw [← Fintype.prod_sum (fun (i₂ : Fin W₂) (row : Fin W₂ → Bool) ↦
      ∏ j₂ : Fin W₂, cellWeight ℓ i₂ j₂ (row j₂))]
    have hSumI₂ :
        ∀ i₂ : Fin W₂,
          (∑ row : Fin W₂ → Bool, ∏ j₂ : Fin W₂, cellWeight ℓ i₂ j₂ (row j₂)) =
          if hi : i₂.val < W₁ then
            ∏ j : Fin W₁, edgeWeight (cfg₁ ℓ ⟨i₂.val, hi⟩ j)
          else 1 := by
      intro i₂
      rw [← Fintype.prod_sum (fun (j₂ : Fin W₂) (b : Bool) ↦ cellWeight ℓ i₂ j₂ b)]
      by_cases hi : i₂.val < W₁
      · simp only [hi, ↓reduceDIte]
        have hCol :
            ∀ j₂ : Fin W₂,
              (∑ b : Bool, cellWeight ℓ i₂ j₂ b) =
                if hj : j₂.val < W₁ then
                  edgeWeight (cfg₁ ℓ ⟨i₂.val, hi⟩ ⟨j₂.val, hj⟩)
                else 1 := by
          intro j₂
          dsimp only [cellWeight]
          by_cases hj : j₂.val < W₁
          · simp only [hi, ↓reduceDIte, hj]
            cases cfg₁ ℓ ⟨i₂.val, hi⟩ ⟨j₂.val, hj⟩ <;> simp
          · simp [hi, hj, edgeWeight]
        simp_rw [hCol]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j₂ : Fin W₂ ↦ j₂.val < W₁)]
        have hOne :
            (∏ j₂ ∈ Finset.univ.filter (fun j₂ : Fin W₂ ↦ ¬ j₂.val < W₁),
              if hj : j₂.val < W₁ then edgeWeight (cfg₁ ℓ ⟨i₂.val, hi⟩ ⟨j₂.val, hj⟩) else 1) =
            1 := by
          refine Finset.prod_eq_one fun j₂ hj₂ ↦ ?_
          have hNot : ¬ j₂.val < W₁ := (Finset.mem_filter.mp hj₂).2
          simp [hNot]
        rw [hOne, mul_one]
        symm
        refine Finset.prod_bij (fun j _ ↦ castW j) ?_ ?_ ?_ ?_
        · intro j _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
        · intro j₁ _ j₂ _ hEq
          exact Fin.castLE_injective hW hEq
        · intro j₂ hj₂
          have hj₂Lt : j₂.val < W₁ := (Finset.mem_filter.mp hj₂).2
          exact ⟨⟨j₂.val, hj₂Lt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro j _
          simp [castW, j.isLt]
      · simp only [hi, ↓reduceDIte]
        refine Finset.prod_eq_one fun j₂ _ ↦ ?_
        dsimp only [cellWeight]
        simp [hi, edgeWeight]
    simp_rw [hSumI₂]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i₂ : Fin W₂ ↦ i₂.val < W₁)]
    have hOne :
        (∏ i₂ ∈ Finset.univ.filter (fun i₂ : Fin W₂ ↦ ¬ i₂.val < W₁),
          if hi : i₂.val < W₁ then ∏ j : Fin W₁, edgeWeight (cfg₁ ℓ ⟨i₂.val, hi⟩ j) else 1) =
        1 := by
      refine Finset.prod_eq_one fun i₂ hi₂ ↦ ?_
      have hNot : ¬ i₂.val < W₁ := (Finset.mem_filter.mp hi₂).2
      simp [hNot]
    rw [hOne, mul_one]
    symm
    refine Finset.prod_bij (fun i _ ↦ castW i) ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
    · intro i₁ _ i₂ _ hEq
      exact Fin.castLE_injective hW hEq
    · intro i₂ hi₂
      have hi₂Lt : i₂.val < W₁ := (Finset.mem_filter.mp hi₂).2
      exact ⟨⟨i₂.val, hi₂Lt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _
      simp [castW, i.isLt, edgeWeight]
  let lhsSum : BondConfig W₁ L → ℝ := fun cfg₁ ↦
    if (bondConnectedOutputs cfg₁).Nonempty then bondProbWeight p W₁ L cfg₁ else 0
  rw [thetaBond_def, thetaBond_def]
  calc
    ∑ cfg₁ : BondConfig W₁ L, lhsSum cfg₁
      = ∑ cfg₁ : BondConfig W₁ L, ∑ cfg₂ : BondConfig W₂ L,
          if (bondConnectedOutputs cfg₁).Nonempty ∧ proj cfg₂ = cfg₁ then
            bondProbWeight p W₂ L cfg₂
          else 0 := by
          refine Finset.sum_congr rfl fun cfg₁ _ ↦ ?_
          dsimp only [lhsSum]
          by_cases hC₁ : (bondConnectedOutputs cfg₁).Nonempty
          · rw [ite_eq_left_iff.mpr (fun h ↦ (h hC₁).elim), ← hFiberSum cfg₁]
            refine Finset.sum_congr rfl fun cfg₂ _ ↦ ?_
            simp [hC₁]
          · rw [ite_eq_right_iff.mpr (fun h ↦ (hC₁ h).elim)]
            symm
            refine Finset.sum_eq_zero fun cfg₂ _ ↦ ?_
            simp [hC₁]
    _ = ∑ cfg₂ : BondConfig W₂ L, ∑ cfg₁ : BondConfig W₁ L,
          if (bondConnectedOutputs cfg₁).Nonempty ∧ proj cfg₂ = cfg₁ then
            bondProbWeight p W₂ L cfg₂
          else 0 := Finset.sum_comm
    _ ≤ ∑ cfg₂ : BondConfig W₂ L,
          if (bondConnectedOutputs cfg₂).Nonempty then bondProbWeight p W₂ L cfg₂ else 0 := by
          refine Finset.sum_le_sum fun cfg₂ _ ↦ ?_
          rw [Finset.sum_eq_single (proj cfg₂)]
          · by_cases hC₁ : (bondConnectedOutputs (proj cfg₂)).Nonempty
            · have hC₂ : (bondConnectedOutputs cfg₂).Nonempty := hConnMono cfg₂ hC₁
              simp [hC₁, hC₂]
            · have hWt : 0 ≤ bondProbWeight p W₂ L cfg₂ := bondProbWeight_nonneg hp₀ hp₁ W₂ L cfg₂
              rw [ite_eq_right_iff.mpr (fun h ↦ (hC₁ h.1).elim)]
              split_ifs
              · exact hWt
              · exact le_rfl
          · intro cfg₁ _ hNe
            exact ite_eq_right_iff.mpr fun h ↦ (hNe h.2.symm).elim
          · intro hNot
            exact False.elim (hNot (Finset.mem_univ (proj cfg₂)))

/-! ### Section 3.3: Coupling Bond Percolation to Site Percolation (Lemma 3.11) -/

/-- For $p \in [0, 1]$ and $W, L \in \mathbb{N}$, coupling bond percolation to site percolation
via incoming-edge deletion at each hidden vertex gives
$\theta^{\mathrm{bond}}(p, W, L) \le \theta^{\mathrm{site}}(p^W, W, L)$ (which equals
$(1 - p^{W^2})^L$ when $W > 0$; see `thetaBond_le_one_sub_pow_sq_pow`). -/
theorem thetaBond_le_thetaSite_pow {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W L : ℕ) :
    thetaBond p W L ≤ thetaSite (p ^ W) W L := by
  classical
  let couple : BondConfig W L → SiteConfig W L := fun cfg ℓ j ↦
    decide (∃ i : Fin W, cfg ℓ.castSucc i j = true)
  have hReachSub : ∀ (cfg : BondConfig W L) (ℓ : Fin (L + 1)),
      bondReachableAt cfg ℓ.castSucc ⊆ siteHiddenReachableAt (couple cfg) ℓ := by
    intro cfg
    refine Fin.induction (by simp) fun ℓ ih ↦ ?_
    have hSucc : ℓ.succ.castSucc = ℓ.castSucc.succ := rfl
    rw [hSucc, bondReachableAt_succ, siteHiddenReachableAt_succ]
    intro j hj
    rw [mem_bondStepReachable] at hj
    rcases hj with ⟨i, hi, hEdge⟩
    have hiSite : i ∈ siteHiddenReachableAt (couple cfg) ℓ.castSucc := ih hi
    have hLayerNon : (siteHiddenReachableAt (couple cfg) ℓ.castSucc).Nonempty := ⟨i, hiSite⟩
    rw [siteStepReachable_def, ite_eq_left_iff.mpr (fun h ↦ (h hLayerNon).elim), Finset.mem_filter]
    refine ⟨Finset.mem_univ j, ?_⟩
    dsimp [couple]
    exact decide_eq_true ⟨i, hEdge⟩
  have hConnMono : ∀ cfg : BondConfig W L,
      (bondConnectedOutputs cfg).Nonempty → (siteConnectedOutputs (couple cfg)).Nonempty := by
    intro cfg hConn
    rcases hConn with ⟨j, hj⟩
    rw [bondConnectedOutputs_def] at hj
    have hLast : (Fin.last (L + 1) : Fin (L + 2)) = (Fin.last L).succ := rfl
    rw [hLast, bondReachableAt_succ, mem_bondStepReachable] at hj
    rcases hj with ⟨i, hi, _⟩
    have hiSite : i ∈ siteHiddenReachableAt (couple cfg) (Fin.last L) :=
      hReachSub cfg (Fin.last L) hi
    have hNon : (siteHiddenReachableAt (couple cfg) (Fin.last L)).Nonempty := ⟨i, hiSite⟩
    rw [siteConnectedOutputs_def, ite_eq_left_iff.mpr (fun h ↦ (h hNon).elim)]
    exact ⟨j, Finset.mem_univ j⟩
  have hFiberWeight : ∀ s : SiteConfig W L,
      (∑ cfg : BondConfig W L,
        if couple cfg = s then bondProbWeight p W L cfg else 0) =
      siteProbWeight (p ^ W) W L s := by
    intro s
    have hCoupleIff : ∀ cfg : BondConfig W L,
        couple cfg = s ↔
          ∀ (ℓ : Fin (L + 1)), ∀ hℓ : ℓ.val < L, ∀ j : Fin W,
            (∃ i : Fin W, cfg ℓ i j = true) ↔ s ⟨ℓ.val, hℓ⟩ j = true := by
      intro cfg
      constructor
      · intro hEq ℓ hℓ j
        have h := congrArg (fun c : SiteConfig W L ↦ c ⟨ℓ.val, hℓ⟩ j) hEq
        dsimp [couple] at h
        exact (decide_eq_true_iff (p := ∃ i : Fin W, cfg ℓ i j = true)).symm.trans (by rw [h])
      · intro hAll
        ext ℓ j
        have h := hAll ℓ.castSucc ℓ.isLt j
        dsimp [couple]
        have hFin : (⟨(ℓ.castSucc : Fin (L + 1)).val, ℓ.isLt⟩ : Fin L) = ℓ := by ext; rfl
        rw [hFin] at h
        exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans h)
    have hRewrite :
        (∑ cfg : BondConfig W L,
          if couple cfg = s then bondProbWeight p W L cfg else 0) =
        ∑ cfg : BondConfig W L,
          ∏ ℓ : Fin (L + 1),
            if hℓ : ℓ.val < L then
              ∏ j : Fin W,
                if ((∃ i : Fin W, cfg ℓ i j = true) ↔ s ⟨ℓ.val, hℓ⟩ j = true) then
                  ∏ i : Fin W, (if cfg ℓ i j then 1 - p else p)
                else 0
            else bondLayerProbWeight p W (cfg ℓ) := by
      refine Finset.sum_congr rfl fun cfg _ ↦ ?_
      rw [if_ctx_congr (hCoupleIff cfg) (fun _ ↦ rfl) (fun _ ↦ rfl)]
      split_ifs with hAll
      · rw [bondProbWeight_def]
        refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
        split_ifs with hℓ
        · rw [bondLayerProbWeight_def, Finset.prod_comm]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          exact (ite_eq_left_iff.mpr fun hNot ↦ (hNot (hAll ℓ hℓ j)).elim).symm
        · rfl
      · push Not at hAll
        rcases hAll with ⟨ℓ₀, hℓ₀, j₀, hNe⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ ℓ₀) ?_
        simp only [hℓ₀, ↓reduceDIte]
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        refine ite_eq_right_iff.mpr fun hEq ↦ False.elim ?_
        rcases hNe with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 (hEq.mp h1)
        · obtain ⟨i₀, hi₀⟩ := hEq.mpr h2
          exact h1 i₀ hi₀
    rw [hRewrite]
    rw [← Fintype.prod_sum (fun (ℓ : Fin (L + 1)) (layer : Fin W → Fin W → Bool) ↦
      if hℓ : ℓ.val < L then
        ∏ j : Fin W,
          if ((∃ i : Fin W, layer i j = true) ↔ s ⟨ℓ.val, hℓ⟩ j = true) then
            ∏ i : Fin W, (if layer i j then 1 - p else p)
          else 0
      else bondLayerProbWeight p W layer)]
    have hLayerSum : ∀ ℓ : Fin (L + 1),
        (∑ layer : Fin W → Fin W → Bool,
          if hℓ : ℓ.val < L then
            ∏ j : Fin W,
              if ((∃ i : Fin W, layer i j = true) ↔ s ⟨ℓ.val, hℓ⟩ j = true) then
                ∏ i : Fin W, (if layer i j then 1 - p else p)
              else 0
          else bondLayerProbWeight p W layer) =
        if hℓ : ℓ.val < L then siteLayerProbWeight (p ^ W) W (s ⟨ℓ.val, hℓ⟩) else 1 := by
      intro ℓ
      by_cases hℓ : ℓ.val < L
      · have hLhsEq :
            (∑ layer : Fin W → Fin W → Bool,
              if hℓ' : ℓ.val < L then
                ∏ j : Fin W,
                  if ((∃ i : Fin W, layer i j = true) ↔ s ⟨ℓ.val, hℓ'⟩ j = true) then
                    ∏ i : Fin W, (if layer i j then 1 - p else p)
                  else 0
              else bondLayerProbWeight p W layer) =
            ∑ cols : Fin W → Fin W → Bool,
              ∏ j : Fin W,
                if ((∃ i : Fin W, cols j i = true) ↔ s ⟨ℓ.val, hℓ⟩ j = true) then
                  ∏ i : Fin W, (if cols j i then 1 - p else p)
                else 0 := by
          refine Fintype.sum_equiv (Equiv.piComm fun _ _ ↦ Bool) _ _ fun layer ↦ ?_
          simp only [hℓ, ↓reduceDIte]
          rfl
        rw [hLhsEq]
        simp only [hℓ, ↓reduceDIte]
        rw [← Fintype.prod_sum (fun (j : Fin W) (col : Fin W → Bool) ↦
          if ((∃ i : Fin W, col i = true) ↔ s ⟨ℓ.val, hℓ⟩ j = true) then
            ∏ i : Fin W, (if col i then 1 - p else p)
          else 0)]
        rw [siteLayerProbWeight_def]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        cases hs : s ⟨ℓ.val, hℓ⟩ j
        · simp only [Bool.false_eq_true, iff_false]
          have hAllFalse := sum_siteLayerProbWeight_all_false p W
          rw [← hAllFalse]
          refine Finset.sum_congr rfl fun col _ ↦ ?_
          have hIffF : (¬ ∃ i : Fin W, col i = true) ↔ (∀ i : Fin W, col i = false) := by
            simp only [not_exists]
            exact ⟨fun h i ↦ Bool.eq_false_iff.mpr (h i),
              fun h i hT ↦ by rw [h i] at hT; contradiction⟩
          exact if_ctx_congr hIffF (fun _ ↦ (siteLayerProbWeight_def p W col).symm) (fun _ ↦ rfl)
        · simp only [iff_true]
          refine (Finset.sum_congr rfl fun col _ ↦ ?_).trans
            (sum_siteLayerProbWeight_exists_true p W)
          exact if_ctx_congr Iff.rfl (fun _ ↦ (siteLayerProbWeight_def p W col).symm) (fun _ ↦ rfl)
      · have hLhsEq :
            (∑ layer : Fin W → Fin W → Bool,
              if hℓ' : ℓ.val < L then
                ∏ j : Fin W,
                  if ((∃ i : Fin W, layer i j = true) ↔ s ⟨ℓ.val, hℓ'⟩ j = true) then
                    ∏ i : Fin W, (if layer i j then 1 - p else p)
                  else 0
              else bondLayerProbWeight p W layer) =
            ∑ layer : Fin W → Fin W → Bool, bondLayerProbWeight p W layer := by
          refine Finset.sum_congr rfl fun layer _ ↦ ?_
          simp only [hℓ, ↓reduceDIte]
        rw [hLhsEq, dite_eq_right_iff.mpr (fun h ↦ (hℓ h).elim)]
        exact sum_bondLayerProbWeight p W
    simp_rw [hLayerSum, Fin.prod_univ_castSucc]
    have hLastNot : ¬ ((Fin.last L : Fin (L + 1)).val < L) := by simp
    rw [dite_eq_right_iff.mpr (fun h ↦ (hLastNot h).elim), mul_one, siteProbWeight_def]
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    simp only [Fin.val_castSucc, ℓ.isLt, ↓reduceDIte]
  calc
    thetaBond p W L
      = ∑ cfg : BondConfig W L,
          if (bondConnectedOutputs cfg).Nonempty then bondProbWeight p W L cfg else 0 :=
          thetaBond_def p W L
    _ ≤ ∑ cfg : BondConfig W L,
          if (siteConnectedOutputs (couple cfg)).Nonempty then bondProbWeight p W L cfg else 0 := by
          refine Finset.sum_le_sum fun cfg _ ↦ ?_
          have hWt := bondProbWeight_nonneg hp₀ hp₁ W L cfg
          split_ifs with h1 h2
          · exact le_rfl
          · exact False.elim (h2 (hConnMono cfg h1))
          · exact hWt
          · exact le_rfl
    _ = ∑ s : SiteConfig W L, ∑ cfg : BondConfig W L,
          if couple cfg = s then
            (if (siteConnectedOutputs s).Nonempty then bondProbWeight p W L cfg else 0)
          else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun cfg _ ↦ ?_
          symm
          rw [Finset.sum_eq_single (couple cfg)]
          · simp
          · intro s _ hNe
            exact ite_eq_right_iff.mpr fun hEq ↦ (hNe hEq.symm).elim
          · intro hNot
            exact False.elim (hNot (Finset.mem_univ (couple cfg)))
    _ = ∑ s : SiteConfig W L,
          if (siteConnectedOutputs s).Nonempty then siteProbWeight (p ^ W) W L s else 0 := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          by_cases hConn : (siteConnectedOutputs s).Nonempty
          · rw [ite_eq_left_iff.mpr (fun h ↦ (h hConn).elim), ← hFiberWeight s]
            refine Finset.sum_congr rfl fun cfg _ ↦ ?_
            simp [hConn]
          · rw [ite_eq_right_iff.mpr (fun h ↦ (hConn h).elim)]
            refine Finset.sum_eq_zero fun cfg _ ↦ ?_
            simp [hConn]
    _ = thetaSite (p ^ W) W L := (thetaSite_def (p ^ W) W L).symm

/-- For $p \in [0, 1]$, $W > 0$, and $L \in \mathbb{N}$,
$\theta^{\mathrm{bond}}(p, W, L) \le (1 - p^{W^2})^L$. -/
theorem thetaBond_le_one_sub_pow_sq_pow {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {W : ℕ} (hW : 0 < W) (L : ℕ) :
    thetaBond p W L ≤ (1 - p ^ (W ^ 2)) ^ L := by
  refine (thetaBond_le_thetaSite_pow hp₀ hp₁ W L).trans ?_
  rw [thetaSite_eq (p ^ W) hW L, ← pow_mul, ← sq W]

/-! ### Shared Asymptotic Helpers for Bond Percolation Scaling -/

private lemma one_mem_bondCritSet (W : ℕ → ℕ) :
    (1 : ℝ) ∈
      { p ∈ Set.Icc (0 : ℝ) 1 |
        Tendsto (fun n : ℕ ↦ thetaBond p (W n) n) atTop (nhds 0) } :=
  ⟨⟨zero_le_one, le_rfl⟩, by simp [thetaBond_one_prob]⟩

private lemma thetaBond_le_thetaSite_sq {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W L : ℕ) :
    thetaBond p W L ≤ thetaSite p (W ^ 2) L := by
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · simp
  · have hSqPos : 0 < W ^ 2 := pow_pos hW 2
    rw [thetaSite_eq p hSqPos L]
    refine (thetaBond_le_one_sub_pow_sq hp₀ hp₁ W L).trans ?_
    have hBaseNonneg : 0 ≤ 1 - p ^ (W ^ 2) := sub_nonneg.mpr (pow_le_one₀ hp₀ hp₁)
    have hBaseLe : 1 - p ^ (W ^ 2) ≤ 1 := by linarith [pow_nonneg hp₀ (W ^ 2)]
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hBaseNonneg L) hBaseLe

private lemma tendsto_log_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_sqrt_log_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_log_natCast_atTop

private lemma tendsto_log_add_one_div_log :
    Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (nhds 1) := by
  have hHigh : Tendsto (fun n : ℕ ↦ 1 + Real.log 2 / Real.log (n : ℝ)) atTop (nhds 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hHigh ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn1
    have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    exact (one_le_div hLogPos).mpr
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n))
  · filter_upwards [eventually_gt_atTop 1] with n hn1
    have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
    have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    have hLe2n : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ (n : ℝ) from by exact_mod_cast hn1.le]
    have hLogLe :=
      (Real.log_le_log (by positivity) hLe2n).trans_eq (Real.log_mul (by norm_num) hnPos.ne')
    rw [div_le_iff₀ hLogPos, add_mul, one_mul, div_mul_cancel₀ _ hLogPos.ne']
    linarith

private lemma tendsto_div_sqrt_log_atTop_of_isLittleO {W : ℕ → ℕ}
    (hW : (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) =o[atTop] (fun n : ℕ ↦ (W n : ℝ))) :
    Tendsto (fun n : ℕ ↦ (W n : ℝ) / Real.sqrt (Real.log (n : ℝ))) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  set M' := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [hW.bound (inv_pos.mpr hM'), eventually_gt_atTop 1] with n hn hn1
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  have hSqrtPos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hLogPos
  have hBound : Real.sqrt (Real.log (n : ℝ)) ≤ M'⁻¹ * (W n : ℝ) := by
    simpa [Real.norm_of_nonneg hSqrtPos.le, Real.norm_of_nonneg (Nat.cast_nonneg _)] using hn
  have hDiv : M' ≤ (W n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
    rw [le_div_iff₀ hSqrtPos]
    calc
      M' * Real.sqrt (Real.log (n : ℝ)) ≤ M' * (M'⁻¹ * (W n : ℝ)) := by gcongr
      _ = (W n : ℝ) := by rw [← mul_assoc, mul_inv_cancel₀ hM'.ne', one_mul]
  exact (le_max_left M 1).trans hDiv

private lemma eventually_pos_of_eventually_div_sqrt_log_pos {W : ℕ → ℕ}
    (hPos : ∀ᶠ n : ℕ in atTop, 0 < (W n : ℝ) / Real.sqrt (Real.log (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, 0 < W n := by
  filter_upwards [hPos, eventually_gt_atTop 1] with n hn hn1
  have hSqrtPos : 0 < Real.sqrt (Real.log (n : ℝ)) :=
    Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast hn1))
  have hWPos : 0 < (W n : ℝ) := by
    by_contra hLe
    push Not at hLe
    have : (W n : ℝ) / Real.sqrt (Real.log (n : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hLe hSqrtPos.le
    linarith
  exact Nat.cast_pos.mp hWPos

private lemma zero_not_mem_bondCritSet_of_eventually_pos {W : ℕ → ℕ}
    (hW : ∀ᶠ n : ℕ in atTop, 0 < W n) :
    (0 : ℝ) ∉
      { p ∈ Set.Icc (0 : ℝ) 1 |
        Tendsto (fun n : ℕ ↦ thetaBond p (W n) n) atTop (nhds 0) } := by
  intro h0
  have h1 : Tendsto (fun n : ℕ ↦ thetaBond 0 (W n) n) atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hW] with n hn
    exact (thetaBond_zero_prob hn n).symm
  have hEq : (1 : ℝ) = 0 := tendsto_nhds_unique h1 h0.2
  norm_num at hEq

private lemma eventuallyEq_chernoffLog_mul_log (p : ℝ) {W : ℕ → ℕ}
    (hWPos : ∀ᶠ n : ℕ in atTop, 0 < W n) :
    (fun n : ℕ ↦
      Real.log (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) +
        ((W n : ℝ) / Real.sqrt (Real.log (n : ℝ))) ^ 2 *
          (Real.log 2 / (W n : ℝ) + Real.log p / 4))) =ᶠ[atTop]
      (fun n : ℕ ↦
        Real.log ((n + 1 : ℕ) : ℝ) + (W n : ℝ) * Real.log 2 +
          ((W n : ℝ) ^ 2 / 4) * Real.log p) := by
  filter_upwards [eventually_gt_atTop 1, hWPos] with n hn1 hnW
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  have hSqrtSq : Real.sqrt (Real.log (n : ℝ)) ^ 2 = Real.log (n : ℝ) :=
    Real.sq_sqrt hLogPos.le
  have hWPosR : (0 : ℝ) < (W n : ℝ) := Nat.cast_pos.mpr hnW
  rw [div_pow, hSqrtSq]
  field_simp [hLogPos.ne', hWPosR.ne']
  ring

private lemma tendsto_thetaBond_one_of_tendsto_chernoffLog_atBot {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) {W : ℕ → ℕ}
    (hLog : Tendsto (fun n : ℕ ↦
      Real.log ((n + 1 : ℕ) : ℝ) + (W n : ℝ) * Real.log 2 +
        ((W n : ℝ) ^ 2 / 4) * Real.log p) atTop atBot) :
    Tendsto (fun n : ℕ ↦ thetaBond p (W n) n) atTop (nhds 1) := by
  let qW : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ W n * p ^ ((W n : ℝ) ^ 2 / 4)
  have hEqExp : ∀ n : ℕ,
      ((n + 1 : ℕ) : ℝ) * qW n =
        Real.exp (Real.log ((n + 1 : ℕ) : ℝ) + (W n : ℝ) * Real.log 2 +
          ((W n : ℝ) ^ 2 / 4) * Real.log p) := by
    intro n
    have hn1Pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [Real.exp_add, Real.exp_add, Real.exp_log hn1Pos]
    have h2 : Real.exp ((W n : ℝ) * Real.log 2) = (2 : ℝ) ^ W n := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    have hpPow : Real.exp (((W n : ℝ) ^ 2 / 4) * Real.log p) = p ^ ((W n : ℝ) ^ 2 / 4) := by
      rw [mul_comm, ← Real.rpow_def_of_pos hp₀]
    rw [h2, hpPow, mul_assoc]
  have hScaled : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * qW n) atTop (nhds 0) :=
    (Real.tendsto_exp_atBot.comp hLog).congr (fun n ↦ (hEqExp n).symm)
  let q : ℕ → ℝ := fun m ↦ match m with | 0 => 0 | n + 1 => qW n
  have hQ : Tendsto (fun m : ℕ ↦ (m : ℝ) * (q m) ^ (1 : ℕ)) atTop (nhds 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    simpa [q, pow_one] using hScaled
  have hPowOne : Tendsto (fun n : ℕ ↦ (1 - qW n) ^ (n + 1)) atTop (nhds 1) := by
    have h := (tendsto_one_sub_pow_scaled_one hQ).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, q, pow_one] using h
  have hBound : ∀ᶠ n : ℕ in atTop, qW n ≤ 1 := by
    filter_upwards [hScaled.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    have hqNonneg : 0 ≤ qW n := by positivity
    have hn1Ge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    calc
      qW n = 1 * qW n := (one_mul _).symm
      _ ≤ ((n + 1 : ℕ) : ℝ) * qW n := mul_le_mul_of_nonneg_right hn1Ge hqNonneg
      _ ≤ 1 := hn.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hPowOne tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ thetaBond_le_one hp₀.le hp₁.le _ _)
  filter_upwards [hBound] with n hn
  have hCh := one_sub_chernoff_pow_le_thetaBond hp₀ hp₁ (W := W n) n
    (by rw [rpow_bondChernoffExponent_eq hp₀ hp₁.ne (W n)]; linarith)
  rwa [rpow_bondChernoffExponent_eq hp₀ hp₁.ne (W n)] at hCh

/-! ### Section 3.2: Noncritical Bond Scaling (Proposition 3.6) -/

/-- If $p \in (0, 1)$ and $W(n) = \omega(\sqrt{\log n})$, then
$\theta_n^{\mathrm{bond}}(p) \to 1$ as $n \to \infty$. -/
theorem tendsto_thetaBond_one_of_omega_sqrt_log {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {W : ℕ → ℕ}
    (hW : (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) =o[atTop] (fun n : ℕ ↦ (W n : ℝ))) :
    Tendsto (fun n : ℕ ↦ thetaBond p (W n) n) atTop (nhds 1) := by
  have hDiv := tendsto_div_sqrt_log_atTop_of_isLittleO hW
  have hWAtTop : Tendsto (fun n : ℕ ↦ (W n : ℝ)) atTop atTop := by
    refine (hDiv.atTop_mul_atTop₀ tendsto_sqrt_log_natCast_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn1
    have hSqrtNe : Real.sqrt (Real.log (n : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast hn1))).ne'
    exact div_mul_cancel₀ _ hSqrtNe
  have hTail :
      Tendsto (fun n : ℕ ↦ Real.log 2 / (W n : ℝ) + Real.log p / 4) atTop
        (nhds (Real.log p / 4)) := by
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop hWAtTop).add (tendsto_const_nhds (x := Real.log p / 4))
  have hSq :
      Tendsto (fun n : ℕ ↦ ((W n : ℝ) / Real.sqrt (Real.log (n : ℝ))) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hDiv
  have hNeg : Real.log p / 4 < 0 := div_neg_of_neg_of_pos (Real.log_neg hp₀ hp₁) (by norm_num)
  have hFactor :
      Tendsto (fun n : ℕ ↦
        Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) +
          ((W n : ℝ) / Real.sqrt (Real.log (n : ℝ))) ^ 2 *
            (Real.log 2 / (W n : ℝ) + Real.log p / 4)) atTop atBot :=
    tendsto_log_add_one_div_log.add_atBot (hSq.atTop_mul_neg hNeg hTail)
  have hProd :
      Tendsto (fun n : ℕ ↦
        Real.log (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) +
          ((W n : ℝ) / Real.sqrt (Real.log (n : ℝ))) ^ 2 *
            (Real.log 2 / (W n : ℝ) + Real.log p / 4))) atTop atBot := by
    simpa only [Function.comp_def, mul_neg, neg_neg] using
      tendsto_neg_atTop_atBot.comp
        (tendsto_log_natCast_atTop.atTop_mul_atTop₀ (tendsto_neg_atBot_atTop.comp hFactor))
  exact tendsto_thetaBond_one_of_tendsto_chernoffLog_atBot hp₀ hp₁
    (hProd.congr' (eventuallyEq_chernoffLog_mul_log p
      (eventually_pos_of_eventually_div_sqrt_log_pos (hDiv.eventually_gt_atTop 0))))

/-- If $W(n) = \omega(\sqrt{\log n})$, then the critical percolation threshold for bond
percolation is $p_c = 1$. -/
theorem bondCritThreshold_eq_one_of_omega_sqrt_log {W : ℕ → ℕ}
    (hW : (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) =o[atTop] (fun n : ℕ ↦ (W n : ℝ))) :
    bondCritThreshold W id = 1 := by
  rw [bondCritThreshold_def, critThreshold_def]
  dsimp only [id]
  set S :=
    { p ∈ Set.Icc (0 : ℝ) 1 |
      Tendsto (fun n : ℕ ↦ thetaBond p (W n) n) atTop (nhds 0) }
  have hWPos := eventually_pos_of_eventually_div_sqrt_log_pos
    ((tendsto_div_sqrt_log_atTop_of_isLittleO hW).eventually_gt_atTop 0)
  have hS1 : S = {1} := by
    ext p
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hp ↦ ?_, fun hp ↦ hp ▸ one_mem_bondCritSet W⟩
    rcases eq_or_lt_of_le hp.1.1 with rfl | hpPos
    · exact False.elim (zero_not_mem_bondCritSet_of_eventually_pos hWPos hp)
    · rcases eq_or_lt_of_le hp.1.2 with rfl | hpLt1
      · rfl
      · have h1 := tendsto_thetaBond_one_of_omega_sqrt_log hpPos hpLt1 hW
        have hEq : (1 : ℝ) = 0 := tendsto_nhds_unique h1 hp.2
        norm_num at hEq
  rw [hS1, csInf_singleton]

/-- If $p \in (0, 1)$ and $W(n) = o(\sqrt{\log n})$, then
$\theta_n^{\mathrm{bond}}(p) \to 0$ as $n \to \infty$. -/
theorem tendsto_thetaBond_zero_of_isLittleO_sqrt_log {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {W : ℕ → ℕ}
    (hW : (fun n : ℕ ↦ (W n : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ)))) :
    Tendsto (fun n : ℕ ↦ thetaBond p (W n) n) atTop (nhds 0) := by
  have hSqO : (fun n : ℕ ↦ ((W n ^ 2 : ℕ) : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
    refine (hW.mul hW).congr' (Eventually.of_forall fun n ↦ by push_cast; ring) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    exact Real.mul_self_sqrt (Real.log_nonneg (by exact_mod_cast hn1))
  have hSite := tendsto_thetaSite_zero_of_isLittleO_log hp₀ hp₁ hSqO
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSite
    (fun n ↦ thetaBond_nonneg hp₀.le hp₁.le (W n) n)
    (fun n ↦ thetaBond_le_thetaSite_sq hp₀.le hp₁.le (W n) n)

private lemma bondCritThreshold_eq_zero_of_forall_tendsto_zero {W : ℕ → ℕ}
    (hZero : ∀ {p : ℝ}, 0 < p → p < 1 →
      Tendsto (fun n : ℕ ↦ thetaBond p (W n) n) atTop (nhds 0)) :
    bondCritThreshold W id = 0 := by
  rw [bondCritThreshold_def, critThreshold_def]
  dsimp only [id]
  set S :=
    { p ∈ Set.Icc (0 : ℝ) 1 |
      Tendsto (fun n : ℕ ↦ thetaBond p (W n) n) atTop (nhds 0) }
  have hNonempty : S.Nonempty := ⟨1, one_mem_bondCritSet W⟩
  have hBdd : BddBelow S := bddBelow_critThreshold_set thetaBond W id
  apply le_antisymm
  · by_contra hPos
    push Not at hPos
    set p₀ := min (1 / 2 : ℝ) (sInf S / 2)
    have hp₀Pos : 0 < p₀ := lt_min (by norm_num) (by linarith)
    have hp₀Lt1 : p₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hp₀Mem : p₀ ∈ S := ⟨⟨hp₀Pos.le, hp₀Lt1.le⟩, hZero hp₀Pos hp₀Lt1⟩
    have hInfLe : sInf S ≤ p₀ := csInf_le hBdd hp₀Mem
    have hp₀Lt : p₀ < sInf S := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    linarith
  · exact le_csInf hNonempty fun p hp ↦ hp.1.1

/-- If $W(n) = o(\sqrt{\log n})$, then the critical percolation threshold for bond percolation
is $p_c = 0$. -/
theorem bondCritThreshold_eq_zero_of_isLittleO_sqrt_log {W : ℕ → ℕ}
    (hW : (fun n : ℕ ↦ (W n : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ)))) :
    bondCritThreshold W id = 0 :=
  bondCritThreshold_eq_zero_of_forall_tendsto_zero
    (fun hp₀ hp₁ ↦ tendsto_thetaBond_zero_of_isLittleO_sqrt_log hp₀ hp₁ hW)

/-! ### Section 3.2: Critical Bond Scaling (Proposition 3.7) -/

/-- Under critical square-root logarithmic scaling $W(n) / \sqrt{\log n} \to \sqrt{c}$ with
$c > 0$, if $0 < p < \exp(-4 / c)$, then $\theta_n^{\mathrm{bond}}(p) \to 1$ as $n \to \infty$
(formalized under the intended $\theta_n^{\mathrm{bond}}$ rather than the printed
$\theta_n^{\mathrm{site}}$ typo; `\label{prop:3:bond:2:critical}`). -/
theorem tendsto_thetaBond_one_of_tendsto_div_sqrt_log_lt {p c : ℝ} (hp₀ : 0 < p) (hc : 0 < c)
    {W : ℕ → ℕ}
    (hW : Tendsto (fun n : ℕ ↦ (W n : ℝ) / Real.sqrt (Real.log (n : ℝ))) atTop
      (nhds (Real.sqrt c)))
    (hp : p < Real.exp (-4 / c)) :
    Tendsto (fun n : ℕ ↦ thetaBond p (W n) n) atTop (nhds 1) := by
  have hp₁ : p < 1 := hp.trans (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hc))
  have hWAtTop : Tendsto (fun n : ℕ ↦ (W n : ℝ)) atTop atTop := by
    refine (tendsto_sqrt_log_natCast_atTop.atTop_mul_pos (Real.sqrt_pos.mpr hc) hW).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn1
    have hSqrtNe : Real.sqrt (Real.log (n : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast hn1))).ne'
    exact mul_div_cancel₀ _ hSqrtNe
  have hTail :
      Tendsto (fun n : ℕ ↦ Real.log 2 / (W n : ℝ) + Real.log p / 4) atTop
        (nhds (Real.log p / 4)) := by
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop hWAtTop).add (tendsto_const_nhds (x := Real.log p / 4))
  have hSq :
      Tendsto (fun n : ℕ ↦ ((W n : ℝ) / Real.sqrt (Real.log (n : ℝ))) ^ 2) atTop (nhds c) := by
    simpa only [Real.sq_sqrt hc.le] using hW.pow 2
  have hLogp : Real.log p < -4 / c := by
    rw [← Real.log_exp (-4 / c)]
    exact Real.log_lt_log hp₀ hp
  have hCoeffNeg : 1 + c * (Real.log p / 4) < 0 := by
    have h1 : c * (Real.log p / 4) < c * ((-4 / c) / 4) :=
      mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hLogp (by norm_num)) hc
    have h2 : c * ((-4 / c) / 4) = -1 := by field_simp [hc.ne']
    linarith
  have hFactor :
      Tendsto (fun n : ℕ ↦
        Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) +
          ((W n : ℝ) / Real.sqrt (Real.log (n : ℝ))) ^ 2 *
            (Real.log 2 / (W n : ℝ) + Real.log p / 4)) atTop
        (nhds (1 + c * (Real.log p / 4))) :=
    tendsto_log_add_one_div_log.add (hSq.mul hTail)
  have hProd :
      Tendsto (fun n : ℕ ↦
        Real.log (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) +
          ((W n : ℝ) / Real.sqrt (Real.log (n : ℝ))) ^ 2 *
            (Real.log 2 / (W n : ℝ) + Real.log p / 4))) atTop atBot :=
    tendsto_log_natCast_atTop.atTop_mul_neg hCoeffNeg hFactor
  exact tendsto_thetaBond_one_of_tendsto_chernoffLog_atBot hp₀ hp₁
    (hProd.congr' (eventuallyEq_chernoffLog_mul_log p
      (eventually_pos_of_eventually_div_sqrt_log_pos
        (hW.eventually (lt_mem_nhds (Real.sqrt_pos.mpr hc))))))

/-- Under critical square-root logarithmic scaling $W(n) / \sqrt{\log n} \to \sqrt{c}$ with
$c > 0$, if $\exp(-1 / c) < p < 1$, then $\theta_n^{\mathrm{bond}}(p) \to 0$ as $n \to \infty$
(formalized under the intended $\theta_n^{\mathrm{bond}}$ rather than the printed
$\theta_n^{\mathrm{site}}$ typo; `\label{prop:3:bond:2:critical}`). -/
theorem tendsto_thetaBond_zero_of_tendsto_div_sqrt_log_gt {p c : ℝ} (hp₁ : p < 1) (hc : 0 < c)
    {W : ℕ → ℕ}
    (hW : Tendsto (fun n : ℕ ↦ (W n : ℝ) / Real.sqrt (Real.log (n : ℝ))) atTop
      (nhds (Real.sqrt c)))
    (hp : Real.exp (-1 / c) < p) :
    Tendsto (fun n : ℕ ↦ thetaBond p (W n) n) atTop (nhds 0) := by
  have hp₀ : 0 < p := (Real.exp_pos _).trans hp
  have hDivSq : Tendsto (fun n : ℕ ↦ ((W n ^ 2 : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (nhds c) := by
    have hPow :
        Tendsto (fun n : ℕ ↦ ((W n : ℝ) / Real.sqrt (Real.log (n : ℝ))) ^ 2) atTop (nhds c) := by
      simpa only [Real.sq_sqrt hc.le] using hW.pow 2
    refine hPow.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn1
    have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    rw [div_pow, Real.sq_sqrt hLogPos.le]
    push_cast
    rfl
  have hSite := tendsto_thetaSite_zero_of_tendsto_div_log_gt hp₁ hc hDivSq hp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSite
    (fun n ↦ thetaBond_nonneg hp₀.le hp₁.le (W n) n)
    (fun n ↦ thetaBond_le_thetaSite_sq hp₀.le hp₁.le (W n) n)

/-- If $c > 0$ and $W(n) / \sqrt{\log n} \to \sqrt{c}$, then the critical percolation
threshold for bond percolation satisfies $p_c \in [\exp(-4 / c), \exp(-1 / c)]$. -/
theorem bondCritThreshold_mem_Icc_of_tendsto_div_sqrt_log {c : ℝ} (hc : 0 < c) {W : ℕ → ℕ}
    (hW : Tendsto (fun n : ℕ ↦ (W n : ℝ) / Real.sqrt (Real.log (n : ℝ))) atTop
      (nhds (Real.sqrt c))) :
    bondCritThreshold W id ∈ Set.Icc (Real.exp (-4 / c)) (Real.exp (-1 / c)) := by
  rw [bondCritThreshold_def, critThreshold_def]
  dsimp only [id]
  set S :=
    { p ∈ Set.Icc (0 : ℝ) 1 |
      Tendsto (fun n : ℕ ↦ thetaBond p (W n) n) atTop (nhds 0) }
  set pHigh := Real.exp (-1 / c)
  have hpHighPos : 0 < pHigh := Real.exp_pos _
  have hpHighLt1 : pHigh < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hc)
  have hNonempty : S.Nonempty := ⟨1, one_mem_bondCritSet W⟩
  have hBdd : BddBelow S := bddBelow_critThreshold_set thetaBond W id
  have hWPos := eventually_pos_of_eventually_div_sqrt_log_pos
    (hW.eventually (lt_mem_nhds (Real.sqrt_pos.mpr hc)))
  refine ⟨?_, ?_⟩
  · refine le_csInf hNonempty fun p hp ↦ ?_
    by_contra hLt
    push Not at hLt
    rcases eq_or_lt_of_le hp.1.1 with rfl | hpPos
    · exact zero_not_mem_bondCritSet_of_eventually_pos hWPos hp
    · have h1 := tendsto_thetaBond_one_of_tendsto_div_sqrt_log_lt hpPos hc hW hLt
      have hEq : (1 : ℝ) = 0 := tendsto_nhds_unique h1 hp.2
      norm_num at hEq
  · by_contra hGt
    push Not at hGt
    set p₀ := min ((pHigh + 1) / 2) ((pHigh + sInf S) / 2)
    have hp₀Gt : pHigh < p₀ := lt_min (by linarith) (by linarith)
    have hp₀Lt1 : p₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hp₀Pos : 0 < p₀ := hpHighPos.trans hp₀Gt
    have hp₀Mem : p₀ ∈ S :=
      ⟨⟨hp₀Pos.le, hp₀Lt1.le⟩,
        tendsto_thetaBond_zero_of_tendsto_div_sqrt_log_gt hp₀Lt1 hc hW hp₀Gt⟩
    have hInfLe : sInf S ≤ p₀ := csInf_le hBdd hp₀Mem
    have hp₀LtInf : p₀ < sInf S := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    linarith

/-! ### Polynomial-Logarithmic Width Specializations (`bondScaledWidth`) -/

/-- Scaled network width $W(n) = \lfloor (C \log n)^\tau \rfloor$ for polynomial-logarithmic
bond percolation scaling regimes. -/
noncomputable def bondScaledWidth (C τ : ℝ) (n : ℕ) : ℕ :=
  Nat.floor ((C * Real.log (n : ℝ)) ^ τ)

lemma bondScaledWidth_def (C τ : ℝ) (n : ℕ) :
    bondScaledWidth C τ n = Nat.floor ((C * Real.log (n : ℝ)) ^ τ) := by
  rfl

lemma bondScaledWidth_eq_siteScaledWidth {C τ : ℝ} (hC : 0 ≤ C) (n : ℕ) :
    bondScaledWidth C τ n = siteScaledWidth C 0 τ n := by
  rw [bondScaledWidth_def, siteScaledWidth_def]
  have hNonneg : 0 ≤ (C * Real.log (n : ℝ)) ^ τ := by
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp only [Nat.cast_zero, Real.log_zero, mul_zero]
      exact Real.rpow_nonneg le_rfl τ
    · exact Real.rpow_nonneg (mul_nonneg hC (Real.log_nonneg (by exact_mod_cast hn))) τ
  rw [add_zero]
  set x := (C * Real.log (n : ℝ)) ^ τ
  have hFloorNonneg : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hNonneg
  symm
  rw [← Int.ofNat_inj, Int.toNat_of_nonneg hFloorNonneg]
  exact Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hNonneg,
    by exact_mod_cast Nat.lt_floor_add_one x⟩

private lemma isLittleO_sqrt_log_bondScaledWidth_of_half_lt_tau {C : ℝ} (hC : 0 < C)
    {τ : ℝ} (hτ : 1 / 2 < τ) :
    (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) =o[atTop]
      (fun n : ℕ ↦ (bondScaledWidth C τ n : ℝ)) := by
  have hτ0 : 0 < τ := by linarith
  have hLim : Tendsto (fun n : ℕ ↦ (C * Real.log (n : ℝ)) ^ τ) atTop atTop :=
    (tendsto_rpow_atTop hτ0).comp (Tendsto.const_mul_atTop hC tendsto_log_natCast_atTop)
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [hLim.eventually_ge_atTop 1] with n hn h0
    have hPos : 0 < bondScaledWidth C τ n := by
      unfold bondScaledWidth
      exact Nat.floor_pos.mpr hn
    exact False.elim (hPos.ne' (Nat.cast_eq_zero.mp h0))
  · have hUpper :
        Tendsto (fun n : ℕ ↦ (2 / C ^ τ) * (Real.log (n : ℝ)) ^ (-(τ - 1 / 2))) atTop (nhds 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by linarith : 0 < τ - 1 / 2)).comp
          tendsto_log_natCast_atTop).const_mul (2 / C ^ τ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun n ↦ div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) ?_
    filter_upwards [eventually_gt_atTop 1, hLim.eventually_ge_atTop 2] with n hn1 hn2
    have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    have hWge : (1 / 2 : ℝ) * (C * Real.log (n : ℝ)) ^ τ ≤ (bondScaledWidth C τ n : ℝ) := by
      unfold bondScaledWidth
      have h1 : (C * Real.log (n : ℝ)) ^ τ - 1 < (Nat.floor ((C * Real.log (n : ℝ)) ^ τ) : ℝ) := by
        linarith [Nat.lt_floor_add_one ((C * Real.log (n : ℝ)) ^ τ)]
      linarith
    have hRpowPos : 0 < (C * Real.log (n : ℝ)) ^ τ := by positivity
    have hDivEq :
        Real.sqrt (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ τ =
          (Real.log (n : ℝ)) ^ (-(τ - 1 / 2)) := by
      rw [Real.sqrt_eq_rpow, div_eq_iff (Real.rpow_pos_of_pos hLogPos τ).ne',
        ← Real.rpow_add hLogPos]
      congr 1
      ring
    calc
      Real.sqrt (Real.log (n : ℝ)) / (bondScaledWidth C τ n : ℝ)
        ≤ Real.sqrt (Real.log (n : ℝ)) / ((1 / 2 : ℝ) * (C * Real.log (n : ℝ)) ^ τ) := by
          gcongr
      _ = (2 / C ^ τ) * (Real.sqrt (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ τ) := by
          rw [Real.mul_rpow hC.le hLogPos.le]
          ring
      _ = (2 / C ^ τ) * (Real.log (n : ℝ)) ^ (-(τ - 1 / 2)) := by rw [hDivEq]

private lemma tendsto_bondScaledWidth_div_sqrt_log {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n : ℕ ↦ (bondScaledWidth C (1 / 2) n : ℝ) / Real.sqrt (Real.log (n : ℝ)))
      atTop (nhds (Real.sqrt C)) := by
  have hLowLim :
      Tendsto (fun n : ℕ ↦ Real.sqrt C - 1 / Real.sqrt (Real.log (n : ℝ))) atTop
        (nhds (Real.sqrt C)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := Real.sqrt C)).sub
      (tendsto_const_nhds.div_atTop tendsto_sqrt_log_natCast_atTop)
  have hBounds : ∀ᶠ n : ℕ in atTop,
      Real.sqrt C - 1 / Real.sqrt (Real.log (n : ℝ)) ≤
        (bondScaledWidth C (1 / 2) n : ℝ) / Real.sqrt (Real.log (n : ℝ)) ∧
      (bondScaledWidth C (1 / 2) n : ℝ) / Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt C := by
    filter_upwards [eventually_gt_atTop 1] with n hn1
    have hSqrtPos : 0 < Real.sqrt (Real.log (n : ℝ)) :=
      Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast hn1))
    have hPowEq :
        (C * Real.log (n : ℝ)) ^ (1 / 2 : ℝ) = Real.sqrt C * Real.sqrt (Real.log (n : ℝ)) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hC.le]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hSqrtPos, sub_mul, div_mul_cancel₀ _ hSqrtPos.ne']
      unfold bondScaledWidth
      rw [← hPowEq]
      linarith [Nat.lt_floor_add_one ((C * Real.log (n : ℝ)) ^ (1 / 2 : ℝ))]
    · rw [div_le_iff₀ hSqrtPos]
      unfold bondScaledWidth
      rw [← hPowEq]
      exact Nat.floor_le (by positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLowLim tendsto_const_nhds
    (hBounds.mono fun _ h ↦ h.1) (hBounds.mono fun _ h ↦ h.2)

private lemma isLittleO_sqrt_log_of_eventually_le_rpow {C τ : ℝ} (hC : 0 < C) (hτ₁ : τ < 1 / 2)
    {W : ℕ → ℕ} (hW : ∀ᶠ n : ℕ in atTop, (W n : ℝ) ≤ (C * Real.log (n : ℝ)) ^ τ) :
    (fun n : ℕ ↦ (W n : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn1 h0
    have hSqrtPos : 0 < Real.sqrt (Real.log (n : ℝ)) :=
      Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast hn1))
    linarith
  · have hUpper :
        Tendsto (fun n : ℕ ↦ C ^ τ * (Real.log (n : ℝ)) ^ (-(1 / 2 - τ))) atTop (nhds 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 - τ)).comp
          tendsto_log_natCast_atTop).const_mul (C ^ τ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) ?_
    filter_upwards [hW, eventually_gt_atTop 1] with n hn hn1
    have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    have hDivEq :
        (Real.log (n : ℝ)) ^ τ / Real.sqrt (Real.log (n : ℝ)) =
          (Real.log (n : ℝ)) ^ (-(1 / 2 - τ)) := by
      rw [Real.sqrt_eq_rpow, div_eq_iff (Real.rpow_pos_of_pos hLogPos (1 / 2)).ne',
        ← Real.rpow_add hLogPos]
      congr 1
      ring
    calc
      (W n : ℝ) / Real.sqrt (Real.log (n : ℝ))
        ≤ (C * Real.log (n : ℝ)) ^ τ / Real.sqrt (Real.log (n : ℝ)) := by gcongr
      _ = C ^ τ * ((Real.log (n : ℝ)) ^ τ / Real.sqrt (Real.log (n : ℝ))) := by
          rw [Real.mul_rpow hC.le hLogPos.le, mul_div_assoc]
      _ = C ^ τ * (Real.log (n : ℝ)) ^ (-(1 / 2 - τ)) := by rw [hDivEq]

/-- For the polynomial-logarithmic width `bondScaledWidth C τ`, if $\tau > 1$, then for every
$p \in (0, 1)$ and $C > 0$, $\theta_n^{\mathrm{bond}}(p) \to 1$ as $n \to \infty$. -/
theorem tendsto_thetaBond_one_of_one_lt_tau {p C : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hC : 0 < C)
    {τ : ℝ} (hτ : 1 < τ) :
    Tendsto (fun n : ℕ ↦ thetaBond p (bondScaledWidth C τ n) n) atTop (nhds 1) :=
  tendsto_thetaBond_one_of_omega_sqrt_log hp₀ hp₁
    (isLittleO_sqrt_log_bondScaledWidth_of_half_lt_tau hC (by linarith))

/-- For `bondScaledWidth C 1` with $C > 0$, if $0 < p < \exp(-1 / C)$, then
$\theta_n^{\mathrm{bond}}(p) \to 1$ as $n \to \infty$. -/
theorem tendsto_thetaBond_one_of_tau_eq_one_of_lt {p C : ℝ} (hp₀ : 0 < p) (hC : 0 < C)
    (hp : p < Real.exp (-1 / C)) :
    Tendsto (fun n : ℕ ↦ thetaBond p (bondScaledWidth C 1 n) n) atTop (nhds 1) :=
  tendsto_thetaBond_one_of_omega_sqrt_log hp₀
    (hp.trans (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hC)))
    (isLittleO_sqrt_log_bondScaledWidth_of_half_lt_tau hC (by norm_num))

/-- For `bondScaledWidth C (1 / 2)` with $C > 0$, if $\exp(-1 / C) < p < 1$, then
$\theta_n^{\mathrm{bond}}(p) \to 0$ as $n \to \infty$. -/
theorem tendsto_thetaBond_zero_of_tau_eq_half_of_gt {p C : ℝ} (hp₁ : p < 1) (hC : 0 < C)
    (hp : Real.exp (-1 / C) < p) :
    Tendsto (fun n : ℕ ↦ thetaBond p (bondScaledWidth C (1 / 2) n) n) atTop (nhds 0) :=
  tendsto_thetaBond_zero_of_tendsto_div_sqrt_log_gt hp₁ hC
    (tendsto_bondScaledWidth_div_sqrt_log hC) hp

/-- Polynomial-logarithmic width scaling: if $W(n) = \Omega(\log^\tau(n))$ with $\tau > 1$
(specifically, $c (C \log n)^\tau \le W(n)$ eventually for some $c, C > 0$), then
$\theta^{\mathrm{bond}}(p, W(n), n) \to 1$ for every $p \in (0, 1)$. -/
theorem tendsto_thetaBond_one_of_omega_log_rpow {p C c : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hC : 0 < C) (hc : 0 < c) {τ : ℝ} (hτ : 1 < τ) {W : ℕ → ℕ}
    (hW : ∀ᶠ n : ℕ in atTop, c * (C * Real.log (n : ℝ)) ^ τ ≤ (W n : ℝ)) :
    Tendsto (fun n : ℕ ↦ thetaBond p (W n) n) atTop (nhds 1) := by
  let C' := c ^ (1 / τ) * C
  have hC' : 0 < C' := mul_pos (Real.rpow_pos_of_pos hc _) hC
  have hSuper := tendsto_thetaBond_one_of_one_lt_tau hp₀ hp₁ hC' hτ
  have hLe : ∀ᶠ n : ℕ in atTop, bondScaledWidth C' τ n ≤ W n := by
    filter_upwards [hW, eventually_gt_atTop 1] with n hn hn1
    have hLogNonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1.le)
    have hScaledEq : (C' * Real.log (n : ℝ)) ^ τ = c * (C * Real.log (n : ℝ)) ^ τ := by
      dsimp [C']
      rw [mul_assoc, Real.mul_rpow (Real.rpow_nonneg hc.le _) (mul_nonneg hC.le hLogNonneg),
        ← Real.rpow_mul hc.le, one_div_mul_cancel (by linarith), Real.rpow_one]
    unfold bondScaledWidth
    exact Nat.floor_le_of_le (hScaledEq ▸ hn)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hSuper tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ thetaBond_le_one hp₀.le hp₁.le _ _)
  filter_upwards [hLe] with n hn
  exact thetaBond_mono_width hp₀.le hp₁.le hn n

/-- Polynomial-logarithmic width scaling: if $W(n) = O(\log^\tau(n))$ with
$0 \le \tau < 1 / 2$ (specifically, $W(n) \le c (C \log n)^\tau$ eventually for some
$c, C > 0$), then $\theta^{\mathrm{bond}}(p, W(n), n) \to 0$ for every $p \in (0, 1)$. -/
theorem tendsto_thetaBond_zero_of_isBigO_log_rpow {p C c : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hC : 0 < C) (hc : 0 < c) {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1 / 2) {W : ℕ → ℕ}
    (hW : ∀ᶠ n : ℕ in atTop, (W n : ℝ) ≤ c * (C * Real.log (n : ℝ)) ^ τ) :
    Tendsto (fun n : ℕ ↦ thetaBond p (W n) n) atTop (nhds 0) := by
  rcases eq_or_lt_of_le hτ₀ with rfl | hτPos
  · have hBigO : (fun n : ℕ ↦ (W n : ℝ)) =O[atTop] (fun _ : ℕ ↦ c) := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [hW] with n hn
      rw [Real.rpow_zero, mul_one] at hn
      simpa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hc.le] using hn
    have hConst : (fun _ : ℕ ↦ c) =o[atTop] (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) :=
      Asymptotics.isLittleO_const_left.mpr
        (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_sqrt_log_natCast_atTop))
    exact tendsto_thetaBond_zero_of_isLittleO_sqrt_log hp₀ hp₁ (hBigO.trans_isLittleO hConst)
  · let C₀ := c ^ (1 / τ) * C
    have hC₀ : 0 < C₀ := mul_pos (Real.rpow_pos_of_pos hc _) hC
    have hBound : ∀ᶠ n : ℕ in atTop, (W n : ℝ) ≤ (C₀ * Real.log (n : ℝ)) ^ τ := by
      filter_upwards [hW, eventually_gt_atTop 1] with n hn hn1
      have hLogNonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1.le)
      have hScaledEq : (C₀ * Real.log (n : ℝ)) ^ τ = c * (C * Real.log (n : ℝ)) ^ τ := by
        dsimp [C₀]
        rw [mul_assoc, Real.mul_rpow (Real.rpow_nonneg hc.le _) (mul_nonneg hC.le hLogNonneg),
          ← Real.rpow_mul hc.le, one_div_mul_cancel hτPos.ne', Real.rpow_one]
      exact hScaledEq ▸ hn
    exact tendsto_thetaBond_zero_of_isLittleO_sqrt_log hp₀ hp₁
      (isLittleO_sqrt_log_of_eventually_le_rpow hC₀ hτ₁ hBound)

/-- For `bondScaledWidth C τ` with $C > 0$ and $0 \le \tau < 1 / 2$, for every
$p \in (0, 1)$, $\theta_n^{\mathrm{bond}}(p) \to 0$ as $n \to \infty$. -/
theorem tendsto_thetaBond_zero_of_tau_lt_half {p C : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hC : 0 < C)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1 / 2) :
    Tendsto (fun n : ℕ ↦ thetaBond p (bondScaledWidth C τ n) n) atTop (nhds 0) :=
  tendsto_thetaBond_zero_of_isBigO_log_rpow hp₀ hp₁ hC one_pos hτ₀ hτ₁
    (Eventually.of_forall fun n ↦ by
      unfold bondScaledWidth
      simpa only [one_mul] using
        Nat.floor_le (by positivity : (0 : ℝ) ≤ (C * Real.log (n : ℝ)) ^ τ))

/-- If $C > 0$ and $\tau > 1$, then the critical percolation threshold for
`bondScaledWidth C τ` is $p_c = 1$. -/
theorem bondCritThreshold_eq_one_of_one_lt_tau {C : ℝ} (hC : 0 < C) {τ : ℝ} (hτ : 1 < τ) :
    bondCritThreshold (bondScaledWidth C τ) id = 1 :=
  bondCritThreshold_eq_one_of_omega_sqrt_log
    (isLittleO_sqrt_log_bondScaledWidth_of_half_lt_tau hC (by linarith))

/-- If $C > 0$ and $0 \le \tau < 1 / 2$, then the critical percolation threshold for
`bondScaledWidth C τ` is $p_c = 0$. -/
theorem bondCritThreshold_eq_zero_of_tau_lt_half {C : ℝ} (hC : 0 < C) {τ : ℝ} (hτ₀ : 0 ≤ τ)
    (hτ₁ : τ < 1 / 2) :
    bondCritThreshold (bondScaledWidth C τ) id = 0 :=
  bondCritThreshold_eq_zero_of_forall_tendsto_zero
    (fun hp₀ hp₁ ↦ tendsto_thetaBond_zero_of_tau_lt_half hp₀ hp₁ hC hτ₀ hτ₁)

end Papers.arxiv_2512_13853
