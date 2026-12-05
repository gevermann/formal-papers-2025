module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikael de la Salle, "Random walk on
   hyperbolic groups and proper powers", arXiv:2508.05438v1, https://arxiv.org/abs/2508.05438v1.
   Original paper copyright (c) 2025 Mikael de la Salle, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05438.WalkSplicing

/-!
# Multi-Factor Random-Walk Path Splicing (Lemma 2.1)

This module completes Lemma 2.1 (`\label{lem:geodesic1}`) of de la Salle's paper `arXiv:2508.05438`
for arbitrary $k \ge 2$ factors by induction on $k$ from the two-factor base case in
`Papers.arxiv_2508_05438.WalkSplicing`:

- `Papers.arxiv_2508_05438.walkLaw_real_mulRandomWalk_finProd_le`: general $k \ge 2$ random-walk
  splicing inequality over all $n \in \mathbb{N}$ with logarithmic shift
  $\lfloor C \log(\max(n, 2)) \rfloor_+$.
- `Papers.arxiv_2508_05438.walkLaw_real_mulRandomWalk_finProd_le_ge_two`: specialization to
  $n \ge 2$ recovering the literal shift $\lfloor C \log n \rfloor_+$.

## Source correspondence

- `RW_hyperbolic.tex` (`arXiv:2508.05438`):
  - `\label{lem:geodesic1}` (`walkLaw_real_mulRandomWalk_finProd_le`,
    `walkLaw_real_mulRandomWalk_finProd_le_ge_two`)

## Formalization notes

See `README.md#formalization-notes`: the literal shift $\lfloor C \log n \rfloor$ in
`\label{lem:geodesic1}` fails at $n = 1$ (where $\log 1 = 0$), and is repaired here for all
$n \in \mathbb{N}$ using $\log(\max(n, 2))$, which coincides with $\log n$ for all $n \ge 2$.
-/

public section

namespace Papers.arxiv_2508_05438

open Filter Finset Function MeasureTheory Metric MonoidAlgebra ProbabilityTheory Set TauCeti
open scoped ENNReal MonoidAlgebra Pointwise

section MultiFactorSplicing

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- **Lemma 2.1 (`\label{lem:geodesic1}`, general $k$-fold product)**: for every $k \ge 2$ and
$K \ge 2$, there exist a polynomial $P$ and a constant $C \ge 0$ such that for all
$h_1, \dots, h_k \in G$ with $\sum_{i=1}^k |h_i|_S \le |h_1 \cdots h_k|_S + K$ and all $n \in
\mathbb{N}$,
$\mathbf{P}(g_n = h_1 \cdots h_k) \le P(n) \sum_{n_1 + \dots + n_k = n + \lfloor C \log(\max(n, 2))
\rfloor_+} \prod_{i=1}^k \mathbf{P}(g_{n_i} = h_i)$. -/
theorem walkLaw_real_mulRandomWalk_finProd_le {μ : ℝ[G]} (hμ : μ.IsSymmetricProb)
    (h1 : (1 : G) ∈ μ.coeff.support) (hgen : Subgroup.closure (μ.coeff.support : Set G) = ⊤)
    [Fact (SimpleGraph.mulCayley (μ.coeff.support : Set G)).Connected]
    {δ : ℝ} (hδ : IsHyperbolicConst
      (SimpleGraph.mulCayley (μ.coeff.support : Set G)).toUnitMetricGraph.Point δ)
    {K : ℝ} (hK : 2 ≤ K) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (P : Polynomial ℝ) (C : ℝ), 0 ≤ C ∧ (∀ n : ℕ, 0 ≤ P.eval (n : ℝ)) ∧
      ∀ (n : ℕ) (h : Fin k → G),
        (∑ i : Fin k, (Group.cayleyWordLength (μ.coeff.support : Set G) (h i) : ℝ)) ≤
          (Group.cayleyWordLength (μ.coeff.support : Set G) (finWordProd h) : ℝ) + K →
        (walkLaw μ).real {ω | Group.mulRandomWalk ω n = finWordProd h} ≤
          P.eval (n : ℝ) *
            ∑ m ∈ compositionsFin k (n + ⌊C * Real.log (max (n : ℝ) 2)⌋₊),
              ∏ i : Fin k, (walkLaw μ).real {ω | Group.mulRandomWalk ω (m i) = h i} := by
  classical
  have : Countable G := countable_of_closure_support_eq_top hgen
  let S : Set G := (μ.coeff.support : Set G)
  have hS : Group.IsFiniteSymmGenSet S :=
    ⟨μ.coeff.support.finite_toSet, h1, Set.ext fun g ↦ by
      simp only [S, Set.mem_inv, Finset.mem_coe, hμ.inv_mem_support_iff], hgen⟩
  have h1_ne : μ.coeff.support.Nonempty := ⟨1, h1⟩
  let c : ℝ := μ.coeff.support.inf' h1_ne fun s ↦ μ.coeff s
  have hc_pos : 0 < c := by
    dsimp only [c]
    rw [Finset.lt_inf'_iff]
    intro s hs
    exact lt_of_le_of_ne (hμ.coeff_nonneg s) (Ne.symm (Finsupp.mem_support_iff.mp hs))
  have hc_le_one : c ≤ 1 := (Finset.inf'_le _ h1).trans (by
    rw [← hμ.sum_support_coeff]
    exact Finset.single_le_sum (fun g _ ↦ hμ.coeff_nonneg g) h1)
  have hc_inv_ge_one : 1 ≤ c⁻¹ := (one_le_inv₀ hc_pos).mpr hc_le_one
  obtain ⟨P₂, C₂, hC₂_nn, hP₂_nn, hstep₂⟩ :=
    walkLaw_real_mulRandomWalk_mul_le hμ h1 hgen hδ hK
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    refine ⟨P₂, C₂, hC₂_nn, hP₂_nn, fun n h hquasi ↦ ?_⟩
    have hprod2 : finWordProd h = h 0 * h 1 := by
      simp [finWordProd_def, List.ofFn_succ]
    have hq2 : (Group.cayleyWordLength S (h 0) : ℝ) + (Group.cayleyWordLength S (h 1) : ℝ) ≤
        (Group.cayleyWordLength S (h 0 * h 1) : ℝ) + K := by
      rw [Fin.sum_univ_two, hprod2] at hquasi; exact hquasi
    rw [hprod2]
    refine (hstep₂ n (h 0) (h 1) hq2).trans (mul_le_mul_of_nonneg_left ?_ (hP₂_nn n))
    let emb2 : (ℕ × ℕ) ↪ (Fin 2 → ℕ) :=
      ⟨fun p ↦ ![p.1, p.2], fun p₁ p₂ hp ↦ by
        ext
        · exact congrFun hp 0
        · exact congrFun hp 1⟩
    have hmap : compositionsFin 2 (n + ⌊C₂ * Real.log (max (n : ℝ) 2)⌋₊) =
        (Finset.antidiagonal (n + ⌊C₂ * Real.log (max (n : ℝ) 2)⌋₊)).map emb2 := by
      ext m
      simp only [mem_compositionsFin, Finset.mem_map, Finset.mem_antidiagonal, Prod.exists]
      constructor
      · intro hm
        refine ⟨m 0, m 1, by simpa [Fin.sum_univ_two] using hm, ?_⟩
        ext i; fin_cases i <;> rfl
      · rintro ⟨a, b, hab, rfl⟩
        rw [Fin.sum_univ_two]
        exact hab
    rw [hmap, Finset.sum_map]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [Fin.prod_univ_two]
    exact le_rfl
  | succ d ih =>
    obtain ⟨Pprev, Cprev, hCprev_nn, hPprev_nn, hprev⟩ := ih (by omega)
    let C : ℝ := C₂ + Cprev + 2 * C₂ * Cprev
    have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
    have hlog2_ge : 1 / 2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    have hC_shift : ∀ n : ℕ,
        ⌊C₂ * Real.log (max (n : ℝ) 2)⌋₊ +
          ⌊Cprev * Real.log (max ((n + ⌊C₂ * Real.log (max (n : ℝ) 2)⌋₊ : ℕ) : ℝ) 2)⌋₊ ≤
        ⌊C * Real.log (max (n : ℝ) 2)⌋₊ := fun n ↦ by
      have hlog_ge : 1 / 2 ≤ Real.log (max (n : ℝ) 2) :=
        hlog2_ge.trans (Real.log_le_log zero_lt_two (le_max_right _ _))
      have hmax_pos : 0 < max (n : ℝ) 2 := lt_of_lt_of_le zero_lt_two (le_max_right _ _)
      have hmax_le : max ((n + ⌊C₂ * Real.log (max (n : ℝ) 2)⌋₊ : ℕ) : ℝ) 2 ≤
          (1 + C₂) * max (n : ℝ) 2 := by
        have h1 : ((n + ⌊C₂ * Real.log (max (n : ℝ) 2)⌋₊ : ℕ) : ℝ) ≤
            max (n : ℝ) 2 + C₂ * Real.log (max (n : ℝ) 2) := by
          push_cast
          linarith [le_max_left (n : ℝ) 2,
            Nat.floor_le (mul_nonneg hC₂_nn (by linarith : 0 ≤ Real.log (max (n : ℝ) 2)))]
        have hlog_le : Real.log (max (n : ℝ) 2) ≤ max (n : ℝ) 2 :=
          (Real.log_le_sub_one_of_pos hmax_pos).trans (by linarith)
        have h2 : max (n : ℝ) 2 + C₂ * Real.log (max (n : ℝ) 2) ≤
            (1 + C₂) * max (n : ℝ) 2 := by nlinarith
        exact max_le (h1.trans h2) (by
          have : (2 : ℝ) ≤ max (n : ℝ) 2 := le_max_right _ _
          nlinarith)
      have hlog_step : Real.log (max ((n + ⌊C₂ * Real.log (max (n : ℝ) 2)⌋₊ : ℕ) : ℝ) 2) ≤
          (1 + 2 * C₂) * Real.log (max (n : ℝ) 2) := by
        have hmax2_pos : 0 < max ((n + ⌊C₂ * Real.log (max (n : ℝ) 2)⌋₊ : ℕ) : ℝ) 2 :=
          lt_of_lt_of_le zero_lt_two (le_max_right _ _)
        have h1 := Real.log_le_log hmax2_pos hmax_le
        rw [Real.log_mul (by linarith) hmax_pos.ne'] at h1
        have hlog1c : Real.log (1 + C₂) ≤ C₂ :=
          (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
        nlinarith
      refine Nat.le_floor ?_
      have hlog2_nn : 0 ≤ Real.log (max ((n + ⌊C₂ * Real.log (max (n : ℝ) 2)⌋₊ : ℕ) : ℝ) 2) :=
        Real.log_nonneg (le_trans one_le_two (le_max_right _ _))
      have hf1 := Nat.floor_le (mul_nonneg hC₂_nn (by linarith : 0 ≤ Real.log (max (n : ℝ) 2)))
      have hf2 := Nat.floor_le (mul_nonneg hCprev_nn hlog2_nn)
      rw [Nat.cast_add]
      dsimp only [C]
      nlinarith
    let P_base : Polynomial ℝ :=
      ∑ i ∈ Finset.range (Pprev.natDegree + 1),
        Polynomial.C (|Pprev.coeff i|) * (Polynomial.C (1 + 2 * C₂) * Polynomial.X) ^ i
    let d_pad : ℕ := ⌈C * Real.log c⁻¹⌉₊
    let c₀_pad : ℝ := (c⁻¹) ^ ⌊C * Real.log 2⌋₊
    let P_pad : Polynomial ℝ := Polynomial.C c₀_pad + Polynomial.monomial d_pad 1
    let P : Polynomial ℝ :=
      P₂ * P_pad * (Polynomial.C (P_base.eval (⌊C₂ * Real.log 2⌋₊ : ℝ)) + P_base)
    have hP_base_ge : ∀ x y : ℝ, 0 ≤ x → x ≤ (1 + 2 * C₂) * y →
        Pprev.eval x ≤ P_base.eval y := fun x y hx hxy ↦ by
      rw [Polynomial.eval_eq_sum_range]
      dsimp only [P_base]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_pow, abs_of_nonneg hx]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy i) (abs_nonneg _)
    have hP_base_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ P_base.eval x := fun x hx ↦ by
      dsimp only [P_base]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (abs_nonneg _) (pow_nonneg (mul_nonneg (by linarith) hx) i)
    have hP_pad_ge : ∀ (n Δ : ℕ), Δ ≤ ⌊C * Real.log (max (n : ℝ) 2)⌋₊ →
        (c ^ Δ)⁻¹ ≤ P_pad.eval (n : ℝ) := fun n Δ hΔ ↦ by
      rw [← inv_pow c Δ]
      simp only [P_pad, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_monomial, one_mul]
      by_cases hn2 : n < 2
      · have hlog_eq : Real.log (max (n : ℝ) 2) = Real.log 2 := by
          congr 1; exact max_eq_right (by exact_mod_cast (by omega : n ≤ 2))
        have hΔ2 : Δ ≤ ⌊C * Real.log 2⌋₊ := by rwa [hlog_eq] at hΔ
        exact le_add_of_le_of_nonneg (pow_le_pow_right₀ hc_inv_ge_one hΔ2) (by positivity)
      · have hn_ge2 : 2 ≤ n := by omega
        have hmax_eq : max (n : ℝ) 2 = (n : ℝ) := max_eq_left (by exact_mod_cast hn_ge2)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hΔ_real : (Δ : ℝ) ≤ C * Real.log (n : ℝ) := by
          have hlog_nn : 0 ≤ Real.log (max (n : ℝ) 2) :=
            Real.log_nonneg (by linarith [le_max_right (n : ℝ) 2])
          have hfl := (Nat.cast_le (α := ℝ).mpr hΔ).trans
            (Nat.floor_le (mul_nonneg hC_nn hlog_nn))
          rwa [hmax_eq] at hfl
        have hlog_cinv : 0 ≤ Real.log c⁻¹ := Real.log_nonneg hc_inv_ge_one
        have hlog_n : 0 ≤ Real.log (n : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        have hexp1 : Real.log c⁻¹ * (Δ : ℝ) ≤ Real.log (n : ℝ) * (d_pad : ℝ) := by
          have h1 : Real.log c⁻¹ * (Δ : ℝ) ≤ (C * Real.log c⁻¹) * Real.log (n : ℝ) := by
            calc Real.log c⁻¹ * (Δ : ℝ) = (Δ : ℝ) * Real.log c⁻¹ := by ring
              _ ≤ (C * Real.log (n : ℝ)) * Real.log c⁻¹ :=
                  mul_le_mul_of_nonneg_right hΔ_real hlog_cinv
              _ = (C * Real.log c⁻¹) * Real.log (n : ℝ) := by ring
          calc Real.log c⁻¹ * (Δ : ℝ) ≤ (C * Real.log c⁻¹) * Real.log (n : ℝ) := h1
            _ ≤ (d_pad : ℝ) * Real.log (n : ℝ) :=
                mul_le_mul_of_nonneg_right (Nat.le_ceil _) hlog_n
            _ = Real.log (n : ℝ) * (d_pad : ℝ) := by ring
        have hrpow_le : (c⁻¹) ^ Δ ≤ (n : ℝ) ^ d_pad := by
          rw [← Real.rpow_natCast (c⁻¹) Δ, ← Real.rpow_natCast (n : ℝ) d_pad,
            Real.rpow_def_of_pos (inv_pos.mpr hc_pos), Real.rpow_def_of_pos hn_pos]
          exact Real.exp_le_exp.mpr hexp1
        have hc₀_nn : 0 ≤ c₀_pad := by dsimp only [c₀_pad]; positivity
        exact le_add_of_nonneg_of_le hc₀_nn hrpow_le
    have hP_pad_nn : ∀ n : ℕ, 0 ≤ P_pad.eval (n : ℝ) := fun n ↦
      (by positivity : 0 ≤ (c ^ 0)⁻¹).trans (hP_pad_ge n 0 (Nat.zero_le _))
    have hP_nn : ∀ n : ℕ, 0 ≤ P.eval (n : ℝ) := fun n ↦ by
      simp only [P, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
      exact mul_nonneg (mul_nonneg (hP₂_nn n) (hP_pad_nn n))
        (add_nonneg (hP_base_nn _ (Nat.cast_nonneg _)) (hP_base_nn _ (Nat.cast_nonneg n)))
    refine ⟨P, C, hC_nn, hP_nn, fun n h hquasi ↦ ?_⟩
    set k₀ := 2 + d
    let h_init : Fin k₀ → G := fun i ↦ h i.castSucc
    have hprod_split : finWordProd h = finWordProd h_init * h (Fin.last k₀) :=
      finWordProd_succ h
    have hquasiS : (∑ i : Fin (k₀ + 1), (Group.cayleyWordLength S (h i) : ℝ)) ≤
        (Group.cayleyWordLength S (finWordProd h) : ℝ) + K := hquasi
    have hlen_sum : ∀ {m : ℕ} (f : Fin m → G),
        Group.cayleyWordLength S (finWordProd f) ≤ ∑ i : Fin m, Group.cayleyWordLength S (f i) := by
      intro m
      induction m with
      | zero => intro f; simp
      | succ m ihm =>
        intro f
        rw [finWordProd_succ, Fin.sum_univ_castSucc]
        exact (hS.cayleyWordLength_mul_le _ _).trans (Nat.add_le_add_right (ihm _) _)
    have hsum_cast : (∑ i : Fin (k₀ + 1), (Group.cayleyWordLength S (h i) : ℝ)) =
        (∑ i : Fin k₀, (Group.cayleyWordLength S (h_init i) : ℝ)) +
          (Group.cayleyWordLength S (h (Fin.last k₀)) : ℝ) :=
      Fin.sum_univ_castSucc (fun i : Fin (k₀ + 1) ↦ (Group.cayleyWordLength S (h i) : ℝ))
    have hq_outer : (Group.cayleyWordLength S (finWordProd h_init) : ℝ) +
        (Group.cayleyWordLength S (h (Fin.last k₀)) : ℝ) ≤
        (Group.cayleyWordLength S (finWordProd h_init * h (Fin.last k₀)) : ℝ) + K := by
      rw [← hprod_split]
      have hlen_r : (Group.cayleyWordLength S (finWordProd h_init) : ℝ) ≤
          ∑ i : Fin k₀, (Group.cayleyWordLength S (h_init i) : ℝ) := by
        exact_mod_cast hlen_sum h_init
      linarith
    have hq_inner : (∑ i : Fin k₀, (Group.cayleyWordLength S (h_init i) : ℝ)) ≤
        (Group.cayleyWordLength S (finWordProd h_init) : ℝ) + K := by
      have htri : (Group.cayleyWordLength S (finWordProd h) : ℝ) ≤
          (Group.cayleyWordLength S (finWordProd h_init) : ℝ) +
            (Group.cayleyWordLength S (h (Fin.last k₀)) : ℝ) := by
        rw [hprod_split]; exact_mod_cast hS.cayleyWordLength_mul_le _ _
      linarith
    rw [hprod_split]
    refine (hstep₂ n (finWordProd h_init) (h (Fin.last k₀)) hq_outer).trans ?_
    set M₂ := ⌊C₂ * Real.log (max (n : ℝ) 2)⌋₊
    set M := ⌊C * Real.log (max (n : ℝ) 2)⌋₊
    have hPprev_le : ∀ n₁ ≤ n + M₂,
        Pprev.eval (n₁ : ℝ) ≤
          P_base.eval (⌊C₂ * Real.log 2⌋₊ : ℝ) + P_base.eval (n : ℝ) := fun n₁ hn₁ ↦ by
      by_cases hn0 : n = 0
      · subst hn0
        have hmax0 : max ((0 : ℕ) : ℝ) 2 = 2 := by simp
        have hn₁_le : (n₁ : ℝ) ≤ (1 + 2 * C₂) * (⌊C₂ * Real.log 2⌋₊ : ℝ) := by
          have h1 : n₁ ≤ ⌊C₂ * Real.log 2⌋₊ := by
            simpa [M₂, hmax0] using hn₁
          have h2 : (n₁ : ℝ) ≤ (⌊C₂ * Real.log 2⌋₊ : ℝ) := by exact_mod_cast h1
          nlinarith [Nat.cast_nonneg (α := ℝ) ⌊C₂ * Real.log 2⌋₊]
        exact le_add_of_le_of_nonneg (hP_base_ge _ _ (Nat.cast_nonneg n₁) hn₁_le)
          (hP_base_nn _ (Nat.cast_nonneg 0))
      · have hn1 : 1 ≤ n := by omega
        have hmax_pos : 0 < max (n : ℝ) 2 := lt_of_lt_of_le zero_lt_two (le_max_right _ _)
        have hmax_le_2n : max (n : ℝ) 2 ≤ 2 * (n : ℝ) :=
          max_le (by linarith) (by exact_mod_cast (by omega : 2 ≤ 2 * n))
        have hlog_le_2n : Real.log (max (n : ℝ) 2) ≤ 2 * (n : ℝ) :=
          ((Real.log_le_sub_one_of_pos hmax_pos).trans (sub_le_self _ zero_le_one)).trans
            hmax_le_2n
        have hn₁_le : (n₁ : ℝ) ≤ (1 + 2 * C₂) * (n : ℝ) := by
          have h1 : (n₁ : ℝ) ≤ ((n + M₂ : ℕ) : ℝ) := by exact_mod_cast hn₁
          push_cast at h1
          have hlog_nn : 0 ≤ Real.log (max (n : ℝ) 2) :=
            Real.log_nonneg (by linarith [le_max_right (n : ℝ) 2])
          have h2 := Nat.floor_le (mul_nonneg hC₂_nn hlog_nn)
          nlinarith
        exact le_add_of_nonneg_of_le (hP_base_nn _ (Nat.cast_nonneg _))
          (hP_base_ge _ _ (Nat.cast_nonneg n₁) hn₁_le)
    let M' : ℕ → ℕ := fun n₁ ↦ ⌊Cprev * Real.log (max (n₁ : ℝ) 2)⌋₊
    let B := (Finset.antidiagonal (n + M₂)).sigma fun p ↦ compositionsFin k₀ (p.1 + M' p.1)
    let T := compositionsFin (k₀ + 1) (n + M)
    have hstep_inner : ∑ p ∈ Finset.antidiagonal (n + M₂),
        (walkLaw μ).real {ω | Group.mulRandomWalk ω p.1 = finWordProd h_init} *
          (walkLaw μ).real {ω | Group.mulRandomWalk ω p.2 = h (Fin.last k₀)} ≤
        (P_base.eval (⌊C₂ * Real.log 2⌋₊ : ℝ) + P_base.eval (n : ℝ)) *
          ∑ x ∈ B,
            (∏ i : Fin k₀, (walkLaw μ).real {ω | Group.mulRandomWalk ω (x.2 i) = h_init i}) *
              (walkLaw μ).real {ω | Group.mulRandomWalk ω x.1.2 = h (Fin.last k₀)} := by
      dsimp only [B]
      rw [Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp1_le : p.1 ≤ n + M₂ := by
        have := Finset.mem_antidiagonal.mp hp; omega
      have hprob_nn : 0 ≤ (walkLaw μ).real {ω | Group.mulRandomWalk ω p.2 = h (Fin.last k₀)} :=
        MeasureTheory.measureReal_nonneg
      calc (walkLaw μ).real {ω | Group.mulRandomWalk ω p.1 = finWordProd h_init} *
              (walkLaw μ).real {ω | Group.mulRandomWalk ω p.2 = h (Fin.last k₀)}
          ≤ (Pprev.eval (p.1 : ℝ) *
              ∑ m' ∈ compositionsFin k₀ (p.1 + M' p.1),
                ∏ i : Fin k₀, (walkLaw μ).real {ω | Group.mulRandomWalk ω (m' i) = h_init i}) *
              (walkLaw μ).real {ω | Group.mulRandomWalk ω p.2 = h (Fin.last k₀)} :=
            mul_le_mul_of_nonneg_right (hprev p.1 h_init hq_inner) hprob_nn
        _ ≤ ((P_base.eval (⌊C₂ * Real.log 2⌋₊ : ℝ) + P_base.eval (n : ℝ)) *
              ∑ m' ∈ compositionsFin k₀ (p.1 + M' p.1),
                ∏ i : Fin k₀, (walkLaw μ).real {ω | Group.mulRandomWalk ω (m' i) = h_init i}) *
              (walkLaw μ).real {ω | Group.mulRandomWalk ω p.2 = h (Fin.last k₀)} :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hPprev_le p.1 hp1_le)
              (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
                MeasureTheory.measureReal_nonneg)) hprob_nn
        _ = (P_base.eval (⌊C₂ * Real.log 2⌋₊ : ℝ) + P_base.eval (n : ℝ)) *
              ∑ m' ∈ compositionsFin k₀ (p.1 + M' p.1),
                (∏ i : Fin k₀, (walkLaw μ).real {ω | Group.mulRandomWalk ω (m' i) = h_init i}) *
                  (walkLaw μ).real {ω | Group.mulRandomWalk ω p.2 = h (Fin.last k₀)} := by
            rw [mul_assoc, Finset.sum_mul]
    have hB_to_T : ∑ x ∈ B,
        (∏ i : Fin k₀, (walkLaw μ).real {ω | Group.mulRandomWalk ω (x.2 i) = h_init i}) *
          (walkLaw μ).real {ω | Group.mulRandomWalk ω x.1.2 = h (Fin.last k₀)} ≤
        P_pad.eval (n : ℝ) * ∑ m ∈ T,
          ∏ i : Fin (k₀ + 1), (walkLaw μ).real {ω | Group.mulRandomWalk ω (m i) = h i} := by
      let ψ : (Σ p : ℕ × ℕ, Fin k₀ → ℕ) → (Fin (k₀ + 1) → ℕ) := fun x ↦
        @Fin.snoc k₀ (fun _ ↦ ℕ) x.2 (x.1.2 + ((n + M) - (x.1.1 + M' x.1.1 + x.1.2)))
      have hΔ_le : ∀ x ∈ B, (n + M) - (x.1.1 + M' x.1.1 + x.1.2) ≤ M := fun x hx ↦ by
        have hp_sum : x.1.1 + x.1.2 = n + M₂ :=
          Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hx).1
        omega
      have hΔ_eq : ∀ x ∈ B,
          x.1.1 + M' x.1.1 + (x.1.2 + ((n + M) - (x.1.1 + M' x.1.1 + x.1.2))) = n + M := by
        intro x hx
        have hp_sum : x.1.1 + x.1.2 = n + M₂ :=
          Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hx).1
        have hM'1 : M' x.1.1 ≤ M' (n + M₂) := Nat.floor_mono (mul_le_mul_of_nonneg_left
          (Real.log_le_log (lt_of_lt_of_le zero_lt_two (le_max_right _ _)) (max_le_max_right 2
            (by exact_mod_cast (by omega : x.1.1 ≤ n + M₂)))) hCprev_nn)
        have hshift := hC_shift n
        dsimp only [M', M₂, M] at hM'1 hshift ⊢
        omega
      have hψ_mem : ∀ x ∈ B, ψ x ∈ T := by
        intro x hx
        simp only [T, mem_compositionsFin, ψ]
        rw [Fin.sum_univ_castSucc]
        have hcast : (∑ i : Fin k₀,
            (@Fin.snoc k₀ (fun _ ↦ ℕ) x.2 (x.1.2 + ((n + M) - (x.1.1 + M' x.1.1 + x.1.2))))
              i.castSucc) = ∑ i : Fin k₀, x.2 i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Fin.snoc_castSucc]
        rw [hcast, Fin.snoc_last]
        have hm' := mem_compositionsFin.mp (Finset.mem_sigma.mp hx).2
        rw [hm']
        exact hΔ_eq x hx
      have hψ_inj : Set.InjOn ψ B := by
        intro x hx y hy heq
        have hinit_eq : x.2 = y.2 := by
          ext i
          have h := congrFun heq i.castSucc
          simpa [ψ, Fin.snoc_castSucc] using h
        have hsum_x : (∑ i : Fin k₀, x.2 i) = x.1.1 + M' x.1.1 :=
          mem_compositionsFin.mp (Finset.mem_sigma.mp hx).2
        have hsum_y : (∑ i : Fin k₀, y.2 i) = y.1.1 + M' y.1.1 :=
          mem_compositionsFin.mp (Finset.mem_sigma.mp hy).2
        have hp1_eq : x.1.1 = y.1.1 := by
          have heq_s : x.1.1 + M' x.1.1 = y.1.1 + M' y.1.1 := by rw [← hsum_x, hinit_eq, hsum_y]
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : M' x.1.1 ≤ M' y.1.1 := Nat.floor_mono (mul_le_mul_of_nonneg_left
              (Real.log_le_log (lt_of_lt_of_le zero_lt_two (le_max_right _ _))
                (max_le_max_right 2 (by exact_mod_cast hlt.le))) hCprev_nn)
            omega
          · have hle : M' y.1.1 ≤ M' x.1.1 := Nat.floor_mono (mul_le_mul_of_nonneg_left
              (Real.log_le_log (lt_of_lt_of_le zero_lt_two (le_max_right _ _))
                (max_le_max_right 2 (by exact_mod_cast hgt.le))) hCprev_nn)
            omega
        have hp2_eq : x.1.2 = y.1.2 := by
          have hx12 := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hx).1
          have hy12 := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hy).1
          omega
        exact Sigma.ext (Prod.ext hp1_eq hp2_eq) (heq_of_eq hinit_eq)
      have hsum_inj : ∑ x ∈ B,
          (∏ i : Fin k₀, (walkLaw μ).real {ω | Group.mulRandomWalk ω (x.2 i) = h_init i}) *
            (walkLaw μ).real {ω | Group.mulRandomWalk ω x.1.2 = h (Fin.last k₀)} ≤
          P_pad.eval (n : ℝ) * ∑ x ∈ B,
            ∏ i : Fin (k₀ + 1), (walkLaw μ).real {ω | Group.mulRandomWalk ω (ψ x i) = h i} := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x hx ↦ ?_
        set Δ := (n + M) - (x.1.1 + M' x.1.1 + x.1.2)
        have hlast_bound :
            (walkLaw μ).real {ω | Group.mulRandomWalk ω x.1.2 = h (Fin.last k₀)} ≤
              P_pad.eval (n : ℝ) *
                (walkLaw μ).real {ω | Group.mulRandomWalk ω (x.1.2 + Δ) = h (Fin.last k₀)} := by
          rw [walkLaw_real_mulRandomWalk_eq hμ x.1.2, walkLaw_real_mulRandomWalk_eq hμ (x.1.2 + Δ)]
          have hpad := coeff_pow_mul_le_coeff_pow_add hμ h1 x.1.2 Δ (h (Fin.last k₀))
          calc (μ ^ x.1.2).coeff (h (Fin.last k₀))
              = (c ^ Δ)⁻¹ * (c ^ Δ * (μ ^ x.1.2).coeff (h (Fin.last k₀))) := by
                rw [inv_mul_cancel_left₀ (pow_ne_zero Δ hc_pos.ne')]
            _ ≤ P_pad.eval (n : ℝ) * (μ ^ (x.1.2 + Δ)).coeff (h (Fin.last k₀)) :=
                mul_le_mul (hP_pad_ge n Δ (hΔ_le x hx)) hpad
                  (mul_nonneg (by positivity) ((hμ.pow x.1.2).coeff_nonneg _)) (hP_pad_nn n)
        have hprod_ψ :
            (∏ i : Fin (k₀ + 1), (walkLaw μ).real {ω | Group.mulRandomWalk ω (ψ x i) = h i}) =
              (∏ i : Fin k₀, (walkLaw μ).real {ω | Group.mulRandomWalk ω (x.2 i) = h_init i}) *
                (walkLaw μ).real {ω | Group.mulRandomWalk ω (x.1.2 + Δ) = h (Fin.last k₀)} := by
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun i _ ↦ ?_
            dsimp only [ψ, h_init]
            rw [Fin.snoc_castSucc]
          · simp [ψ, Fin.snoc_last, Δ]
        rw [hprod_ψ]
        have hinit_nn : 0 ≤ ∏ i : Fin k₀,
            (walkLaw μ).real {ω | Group.mulRandomWalk ω (x.2 i) = h_init i} :=
          Finset.prod_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg
        calc (∏ i : Fin k₀, (walkLaw μ).real {ω | Group.mulRandomWalk ω (x.2 i) = h_init i}) *
                (walkLaw μ).real {ω | Group.mulRandomWalk ω x.1.2 = h (Fin.last k₀)}
            ≤ (∏ i : Fin k₀, (walkLaw μ).real {ω | Group.mulRandomWalk ω (x.2 i) = h_init i}) *
                (P_pad.eval (n : ℝ) *
                  (walkLaw μ).real {ω | Group.mulRandomWalk ω (x.1.2 + Δ) = h (Fin.last k₀)}) :=
              mul_le_mul_of_nonneg_left hlast_bound hinit_nn
          _ = P_pad.eval (n : ℝ) *
                ((∏ i : Fin k₀, (walkLaw μ).real {ω | Group.mulRandomWalk ω (x.2 i) = h_init i}) *
                  (walkLaw μ).real {ω | Group.mulRandomWalk ω (x.1.2 + Δ) = h (Fin.last k₀)}) := by
              ring
      refine hsum_inj.trans (mul_le_mul_of_nonneg_left ?_ (hP_pad_nn n))
      exact Finset.sum_le_sum_of_injOn ψ hψ_inj (Finset.image_subset_iff.mpr hψ_mem)
        (fun _ _ ↦ le_rfl) fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg
    have hP_factor : P.eval (n : ℝ) =
        P₂.eval (n : ℝ) * (P_pad.eval (n : ℝ) *
          (P_base.eval (⌊C₂ * Real.log 2⌋₊ : ℝ) + P_base.eval (n : ℝ))) := by
      simp only [P, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]; ring
    rw [hP_factor]
    calc P₂.eval (n : ℝ) *
            ∑ p ∈ Finset.antidiagonal (n + M₂),
              (walkLaw μ).real {ω | Group.mulRandomWalk ω p.1 = finWordProd h_init} *
                (walkLaw μ).real {ω | Group.mulRandomWalk ω p.2 = h (Fin.last k₀)}
        ≤ P₂.eval (n : ℝ) *
            ((P_base.eval (⌊C₂ * Real.log 2⌋₊ : ℝ) + P_base.eval (n : ℝ)) *
              (P_pad.eval (n : ℝ) * ∑ m ∈ T,
                ∏ i : Fin (k₀ + 1), (walkLaw μ).real {ω | Group.mulRandomWalk ω (m i) = h i})) :=
          mul_le_mul_of_nonneg_left (hstep_inner.trans
            (mul_le_mul_of_nonneg_left hB_to_T (add_nonneg (hP_base_nn _ (Nat.cast_nonneg _))
              (hP_base_nn _ (Nat.cast_nonneg n))))) (hP₂_nn n)
      _ = (P₂.eval (n : ℝ) * (P_pad.eval (n : ℝ) *
            (P_base.eval (⌊C₂ * Real.log 2⌋₊ : ℝ) + P_base.eval (n : ℝ)))) *
            ∑ m ∈ T, ∏ i : Fin (k₀ + 1),
              (walkLaw μ).real {ω | Group.mulRandomWalk ω (m i) = h i} := by
          ring

/-- **Lemma 2.1 (`\label{lem:geodesic1}`, exact $\log n$ form for $n \ge 2$)**: specialization of
`walkLaw_real_mulRandomWalk_finProd_le` to $n \ge 2$, where $\max(n, 2) = n$. -/
theorem walkLaw_real_mulRandomWalk_finProd_le_ge_two {μ : ℝ[G]} (hμ : μ.IsSymmetricProb)
    (h1 : (1 : G) ∈ μ.coeff.support) (hgen : Subgroup.closure (μ.coeff.support : Set G) = ⊤)
    [Fact (SimpleGraph.mulCayley (μ.coeff.support : Set G)).Connected]
    {δ : ℝ} (hδ : IsHyperbolicConst
      (SimpleGraph.mulCayley (μ.coeff.support : Set G)).toUnitMetricGraph.Point δ)
    {K : ℝ} (hK : 2 ≤ K) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (P : Polynomial ℝ) (C : ℝ), 0 ≤ C ∧ (∀ n : ℕ, 0 ≤ P.eval (n : ℝ)) ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (h : Fin k → G),
        (∑ i : Fin k, (Group.cayleyWordLength (μ.coeff.support : Set G) (h i) : ℝ)) ≤
          (Group.cayleyWordLength (μ.coeff.support : Set G) (finWordProd h) : ℝ) + K →
        (walkLaw μ).real {ω | Group.mulRandomWalk ω n = finWordProd h} ≤
          P.eval (n : ℝ) *
            ∑ m ∈ compositionsFin k (n + ⌊C * Real.log (n : ℝ)⌋₊),
              ∏ i : Fin k, (walkLaw μ).real {ω | Group.mulRandomWalk ω (m i) = h i} := by
  obtain ⟨P, C, hC, hP, hbound⟩ := walkLaw_real_mulRandomWalk_finProd_le hμ h1 hgen hδ hK hk
  refine ⟨P, C, hC, hP, fun n hn h hquasi ↦ ?_⟩
  have hmax : max (n : ℝ) 2 = (n : ℝ) := max_eq_left (by exact_mod_cast hn)
  simpa [hmax] using hbound n h hquasi

end MultiFactorSplicing

end Papers.arxiv_2508_05438
