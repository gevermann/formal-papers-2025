module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Hasanuzzaman, Abhishikta Das, Sumit Som,
   "Relation-Theoretic Banach Contraction Principle in Topological Spaces with an Application",
   arXiv:2509.10497 (v1), https://arxiv.org/abs/2509.10497, DOI:
   https://doi.org/10.1007/s40995-026-02013-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10497.Examples
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2509.10497v1`

Provides compiling Lean 4 counterexamples on genuine mathematical carriers satisfying all
standing and local assumptions of `Manuscript_RTTBCP.tex`
(`arXiv:2509.10497v1`) for each statement discrepancy documented in
`Papers/arxiv_2509_10497/README.md`:

1. **Discrepancy 1 (Lemma 2.6, lines 140–142)**: omitting symmetry $|g(r, s)| = |g(s, r)|$ allows a
   sequence in $\mathbb{N} \oplus \mathrm{Bool}$ (with discrete topology) to $g$-converge to
   two distinct limits (`err1_not_unique_limit`).
2. **Discrepancy 2 (Theorems 3.2 & 3.3, lines 193–211 & 263–265)**: restricting (g1)–(g3) to
   $(r, u) \in \mathcal{R} \land (t, u) \in \mathcal{R}$ invalidates both fixed-point existence
   on $\mathbb{R}^2$ (`err2_existence_counterexample`) and fixed-point uniqueness on
   $\mathrm{Fin}\, 2 \oplus \mathbb{N}$ (`err2_uniqueness_counterexample`), even when (g2)–(g3)
   hold globally and $S(\Omega)$ is $\mathcal{R}^s$-connected.
3. **Discrepancy 3 (Example 3.5, lines 359–360)**: $S(u, a) = (u^2 / 4, a / 4)$ on $\mathbb{R}^2$
   has two distinct fixed points $(0, 0)$ and $(4, 0)$ (`ex35S_two_fixedPoints` in `Examples.lean`,
   re-exported here as `err3_example35_two_fixedPoints`).
4. **Discrepancy 4 (Corollary 3.6, lines 381–384)**: omitting the hypothesis that $\mathcal{R}$ is
   the universal relation allows multiple fixed points on $\{0, 1\} \subset \mathbb{R}$ with a
   nonempty relation (`err4_corollary36_counterexample`).
5. **Discrepancy 5 (Corollaries 3.8 & 3.10, lines 407–417 & 428–439)**: omitting $\mathcal{R}^s$- /
   $\preceq^s$-connectedness of $S(\Omega)$ allows two distinct fixed points on the two-point
   antichain $\{(1, 0), (0, 1)\} \subset \mathbb{R}^2$ (`err5_corollaries37_38_counterexample`).
6. **Discrepancy 6 (Section 4, line 489)**: defining $g(q_1, q_2) = \sup_{t \in [0, 1]} (q_1(t) -
   q_2(t))$ without absolute values violates both (g1) (`err6_not_isRelRestrictedGCond`) and
   (g2) (`err6_not_symm`), even on $\mathcal{R}$-related functions.

## Main declarations

- `Papers.arxiv_2509_10497.err1_not_unique_limit`
- `Papers.arxiv_2509_10497.err2_existence_counterexample`
- `Papers.arxiv_2509_10497.err2_uniqueness_counterexample`
- `Papers.arxiv_2509_10497.err3_example35_two_fixedPoints`
- `Papers.arxiv_2509_10497.err4_corollary36_counterexample`
- `Papers.arxiv_2509_10497.err5_corollaries37_38_counterexample`
- `Papers.arxiv_2509_10497.err6_not_isRelRestrictedGCond`
- `Papers.arxiv_2509_10497.err6_not_symm`
-/

@[expose] public section

namespace Papers.arxiv_2509_10497

open Filter Topology

section Discrepancy1

/-- Asymmetric distance-like function on $(\mathbb{N} \oplus \mathrm{Bool}) \times
(\mathbb{N} \oplus \mathrm{Bool})$ violating (g2) while satisfying continuity, (g1), and (g3). -/
noncomputable def err1G : (ℕ ⊕ Bool) × (ℕ ⊕ Bool) → ℝ
  | (Sum.inl n, Sum.inl m) => if n = m then 0 else 1
  | (Sum.inl n, Sum.inr _) => (1 / 2 : ℝ) ^ n
  | (Sum.inr b₁, Sum.inr b₂) => if b₁ = b₂ then 0 else 1
  | (Sum.inr _, Sum.inl _) => 1

private lemma err1G_self (x : ℕ ⊕ Bool) : err1G (x, x) = 0 := by
  cases x <;> simp [err1G]

private lemma err1G_nonneg (x y : ℕ ⊕ Bool) : 0 ≤ err1G (x, y) := by
  cases x <;> cases y <;> simp only [err1G]
  · split_ifs <;> norm_num
  · positivity
  · norm_num
  · split_ifs <;> norm_num

private lemma err1G_le_one (x y : ℕ ⊕ Bool) : err1G (x, y) ≤ 1 := by
  cases x <;> cases y <;> simp only [err1G]
  · split_ifs <;> norm_num
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · norm_num
  · split_ifs <;> norm_num

private lemma err1G_eq_one_or_cases (x y : ℕ ⊕ Bool) :
    x = y ∨ (∃ n b, x = Sum.inl n ∧ y = Sum.inr b) ∨ err1G (x, y) = 1 := by
  cases x with
  | inl n =>
    cases y with
    | inl m =>
      by_cases h : n = m
      · exact Or.inl (by subst h; rfl)
      · exact Or.inr (Or.inr (by simp [err1G, h]))
    | inr b => exact Or.inr (Or.inl ⟨n, b, rfl, rfl⟩)
  | inr b₁ =>
    cases y with
    | inl n => exact Or.inr (Or.inr (by simp [err1G]))
    | inr b₂ =>
      by_cases h : b₁ = b₂
      · exact Or.inl (by subst h; rfl)
      · exact Or.inr (Or.inr (by simp [err1G, h]))

/-- **Discrepancy 1 counterexample (Lemma 2.6)**: on $\mathbb{N} \oplus \mathrm{Bool}$ with the
discrete topology, `err1G` is continuous and satisfies $g(r, s) = 0 \implies r = s$ and
$|g(r, s)| \le |g(r, t)| + |g(t, s)|$ everywhere, yet $\mu(n) = \mathrm{inl}\, n$ $g$-converges
to both $\mathrm{inr}\, \mathrm{true}$ and $\mathrm{inr}\, \mathrm{false}$. -/
theorem err1_not_unique_limit :
    Continuous err1G ∧
      (∀ r s : ℕ ⊕ Bool, err1G (r, s) = 0 → r = s) ∧
      (∀ r s t : ℕ ⊕ Bool, |err1G (r, s)| ≤ |err1G (r, t)| + |err1G (t, s)|) ∧
      ∃ μ : ℕ → ℕ ⊕ Bool, ∃ x y : ℕ ⊕ Bool,
        x ≠ y ∧ IsGConvergent err1G μ x ∧ IsGConvergent err1G μ y := by
  refine ⟨continuous_of_discreteTopology, ?_, ?_, ?_⟩
  · intro r s h
    cases r with
    | inl n =>
      cases s with
      | inl m =>
        simp only [err1G] at h
        split_ifs at h with hnm
        · subst hnm; rfl
        · norm_num at h
      | inr b =>
        simp only [err1G] at h
        exact absurd h (by positivity)
    | inr b₁ =>
      cases s with
      | inl n =>
        simp only [err1G] at h
        norm_num at h
      | inr b₂ =>
        simp only [err1G] at h
        split_ifs at h with hb
        · subst hb; rfl
        · norm_num at h
  · intro r s t
    rw [abs_of_nonneg (err1G_nonneg r s), abs_of_nonneg (err1G_nonneg r t),
      abs_of_nonneg (err1G_nonneg t s)]
    rcases err1G_eq_one_or_cases r t with rfl | ⟨n, b, rfl, rfl⟩ | hrt
    · rw [err1G_self]
      linarith
    · rcases err1G_eq_one_or_cases (Sum.inr b) s with rfl | ⟨m, c, hbad, _⟩ | hts
      · rw [err1G_self]
        linarith
      · cases hbad
      · linarith [err1G_le_one (Sum.inl n) s, err1G_nonneg (Sum.inl n) (Sum.inr b)]
    · linarith [err1G_le_one r s, err1G_nonneg t s]
  · refine ⟨Sum.inl, Sum.inr true, Sum.inr false, by decide, ?_, ?_⟩
    · rw [isGConvergent_iff]
      have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      refine hpow.congr fun n ↦ ?_
      simp only [err1G, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)]
    · rw [isGConvergent_iff]
      have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      refine hpow.congr fun n ↦ ?_
      simp only [err1G, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)]

end Discrepancy1

section Discrepancy2Existence

/-- Continuous seminorm-difference $g((a_1, v_1), (a_2, v_2)) = |v_1 - v_2|$ on $\mathbb{R}^2$. -/
noncomputable def err2ExG (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  |p.1.2 - p.2.2|

/-- Translation-contraction self-map $S(a, v) = (a + 1, v / 2)$ on $\mathbb{R}^2$ with no fixed
points. -/
noncomputable def err2ExS (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + 1, p.2 / 2)

/-- Nonempty orbit-step relation on $\mathbb{R}^2$ along
$(n, 2^{-n}) \mapsto (n + 1, 2^{-(n+1)})$. -/
def err2ExR (p q : ℝ × ℝ) : Prop :=
  ∃ n : ℕ, p = ((n : ℝ), (1 / 2 : ℝ) ^ n) ∧
    q = (((n + 1 : ℕ) : ℝ), (1 / 2 : ℝ) ^ (n + 1))

private lemma err2ExR_preserve_seq {μ : ℕ → ℝ × ℝ} (hpres : IsRelPreserving err2ExR μ) :
    ∃ n₀ : ℕ, ∀ k : ℕ, μ k = (((n₀ + k : ℕ) : ℝ), (1 / 2 : ℝ) ^ (n₀ + k)) := by
  rcases hpres 0 with ⟨n₀, h0, _⟩
  refine ⟨n₀, fun k ↦ ?_⟩
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rcases hpres k with ⟨m, hm1, hm2⟩
    have hfst : ((m : ℝ)) = ((n₀ + k : ℕ) : ℝ) := by
      have := congrArg Prod.fst (hm1.symm.trans ih)
      simpa using this
    have hmn : m = n₀ + k := Nat.cast_injective hfst
    subst hmn
    simpa [Nat.add_assoc] using hm2

/-- **Discrepancy 2 existence counterexample (Theorem 3.2)**: on $\Omega = \mathbb{R}^2$ with the
standard topology, `err2ExG` is continuous, satisfies global (g2)–(g3) and relation-restricted
(g1)–(g3) on the nonempty relation `err2ExR`, and satisfies all five hypotheses (i)–(v) of
Theorem 3.2, yet `fixedPointSet err2ExS = ∅`. -/
theorem err2_existence_counterexample :
    Continuous err2ExG ∧
      (∃ p q : ℝ × ℝ, err2ExR p q) ∧
      (∀ r u : ℝ × ℝ, |err2ExG (r, u)| = |err2ExG (u, r)|) ∧
      (∀ r u t : ℝ × ℝ, |err2ExG (r, u)| ≤ |err2ExG (r, t)| + |err2ExG (t, u)|) ∧
      IsRelRestrictedGCond err2ExR err2ExG ∧
      IsGRelComplete err2ExR err2ExG ∧
      IsMapClosed err2ExS err2ExR ∧
      (relSelfSet err2ExS err2ExR).Nonempty ∧
      IsGRelContinuous err2ExR err2ExG err2ExS ∧
      IsTopRelContraction err2ExR err2ExG err2ExS ∧
      fixedPointSet err2ExS = ∅ := by
  have hcont : Continuous err2ExG :=
    continuous_abs.comp ((continuous_snd.comp continuous_fst).sub
      (continuous_snd.comp continuous_snd))
  have hsymm : ∀ r u : ℝ × ℝ, |err2ExG (r, u)| = |err2ExG (u, r)| := fun r u ↦ by
    simp only [err2ExG, abs_abs, abs_sub_comm]
  have htri : ∀ r u t : ℝ × ℝ, |err2ExG (r, u)| ≤ |err2ExG (r, t)| + |err2ExG (t, u)| :=
    fun r u t ↦ by
      simp only [err2ExG, abs_abs]
      exact abs_sub_le r.2 t.2 u.2
  have hgcond : IsRelRestrictedGCond err2ExR err2ExG := by
    refine ⟨?_, fun r u _ _ _ ↦ hsymm r u, fun r u t _ _ ↦ htri r u t⟩
    rintro r u _ ⟨n, rfl, rfl⟩ _ h0
    simp only [err2ExG] at h0
    have heq : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n + 1) := sub_eq_zero.mp (abs_eq_zero.mp h0)
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    linarith [show (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n by ring]
  have hcomp : IsGRelComplete err2ExR err2ExG := by
    intro μ hpres _
    rcases err2ExR_preserve_seq hpres with ⟨n₀, hμ⟩
    refine ⟨(0, 0), ?_⟩
    rw [isGConvergent_iff]
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + n₀)) atTop (nhds 0) :=
      (tendsto_add_atTop_iff_nat n₀).mpr
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    refine hpow.congr fun k ↦ ?_
    rw [hμ k, add_comm k n₀]
    simp only [err2ExG, sub_zero,
      abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n₀ + k))]
  have hclosed : IsMapClosed err2ExS err2ExR := by
    rintro p q ⟨n, rfl, rfl⟩
    refine ⟨n + 1, ?_, ?_⟩
    · simp only [err2ExS, Nat.cast_add, Nat.cast_one]
      ext <;> ring
    · simp only [err2ExS, Nat.cast_add, Nat.cast_one]
      ext <;> ring
  have hnonempty : (relSelfSet err2ExS err2ExR).Nonempty := by
    refine ⟨(0, 1), ⟨0, ?_, ?_⟩⟩
    · simp
    · simp [err2ExS]
  have hrelcont : IsGRelContinuous err2ExR err2ExG err2ExS := by
    intro r μ _ hμ
    rw [isGConvergent_iff] at hμ ⊢
    have hdom : Tendsto (fun n ↦ (1 / 2 : ℝ) * |err2ExG (μ n, r)|) atTop (nhds 0) := by
      simpa only [mul_zero] using hμ.const_mul (1 / 2 : ℝ)
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hdom
    simp only [err2ExG, err2ExS, abs_abs]
    have hdiv : |(μ n).2 / 2 - r.2 / 2| = (1 / 2 : ℝ) * |(μ n).2 - r.2| := by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    linarith
  have hcontr : IsTopRelContraction err2ExR err2ExG err2ExS := by
    refine ⟨1 / 2, by norm_num, by norm_num, fun μ₁ μ₂ _ ↦ ?_⟩
    simp only [err2ExG, err2ExS, abs_abs]
    have hdiv : |μ₁.2 / 2 - μ₂.2 / 2| = (1 / 2 : ℝ) * |μ₁.2 - μ₂.2| := by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    linarith
  have hempty : fixedPointSet err2ExS = ∅ := by
    ext p
    simp only [mem_fixedPointSet, Set.mem_empty_iff_false, iff_false, err2ExS, Prod.ext_iff]
    rintro ⟨h1, _⟩
    linarith
  exact ⟨hcont, ⟨(0, 1), err2ExS (0, 1), ⟨0, by simp, by simp [err2ExS]⟩⟩,
    hsymm, htri, hgcond, hcomp, hclosed, hnonempty, hrelcont, hcontr, hempty⟩

end Discrepancy2Existence

section Discrepancy2Uniqueness

/-- Ultrametric-type function on $\mathrm{Fin}\, 2 \oplus \mathbb{N}$ vanishing between
$\mathrm{inl}\, 0$ and $\mathrm{inl}\, 1$. -/
noncomputable def err2UnG : (Fin 2 ⊕ ℕ) × (Fin 2 ⊕ ℕ) → ℝ
  | (Sum.inl _, Sum.inl _) => 0
  | (Sum.inl _, Sum.inr n) => (1 / 2 : ℝ) ^ n
  | (Sum.inr n, Sum.inl _) => (1 / 2 : ℝ) ^ n
  | (Sum.inr n, Sum.inr m) => if n = m then 0 else (1 / 2 : ℝ) ^ (min n m)

/-- Self-map fixing both $\mathrm{inl}\, 0$ and $\mathrm{inl}\, 1$ while shifting $\mathrm{inr}\, n
\mapsto \mathrm{inr}\, (n + 1)$. -/
def err2UnS : Fin 2 ⊕ ℕ → Fin 2 ⊕ ℕ
  | Sum.inl i => Sum.inl i
  | Sum.inr n => Sum.inr (n + 1)

/-- Symmetric relation on $\mathrm{Fin}\, 2 \oplus \mathbb{N}$ connecting $\mathrm{inl}\, 0$ and
$\mathrm{inl}\, 1$ through $\mathrm{inr}\, n$ while omitting $(\mathrm{inl}\, 0,
\mathrm{inl}\, 1)$. -/
def err2UnR : Fin 2 ⊕ ℕ → Fin 2 ⊕ ℕ → Prop
  | Sum.inl i, Sum.inl j => i = j
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => True
  | Sum.inr _, Sum.inr _ => False

private lemma err2UnG_nonneg (x y : Fin 2 ⊕ ℕ) : 0 ≤ err2UnG (x, y) := by
  cases x <;> cases y <;> simp only [err2UnG]
  · norm_num
  · positivity
  · positivity
  · split_ifs <;> positivity

private lemma err2UnG_symm (x y : Fin 2 ⊕ ℕ) : err2UnG (x, y) = err2UnG (y, x) := by
  cases x <;> cases y <;> simp only [err2UnG]
  · rw [min_comm]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl

private lemma err2UnG_le_of_le {a b : ℕ} (hab : a ≤ b) :
    (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ a :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) hab

private lemma err2UnG_tri (r u t : Fin 2 ⊕ ℕ) :
    err2UnG (r, u) ≤ err2UnG (r, t) + err2UnG (t, u) := by
  cases r with
  | inl i =>
    cases u with
    | inl j =>
      exact add_nonneg (err2UnG_nonneg (Sum.inl i) t) (err2UnG_nonneg t (Sum.inl j))
    | inr n =>
      cases t with
      | inl k => simp [err2UnG]
      | inr m =>
        simp only [err2UnG]
        split_ifs with hmn
        · subst hmn; simp
        · linarith [err2UnG_le_of_le (min_le_right m n),
            show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m by positivity]
  | inr n =>
    cases u with
    | inl j =>
      cases t with
      | inl k => simp [err2UnG]
      | inr m =>
        simp only [err2UnG]
        split_ifs with hnm
        · subst hnm; simp
        · linarith [err2UnG_le_of_le (min_le_left n m),
            show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m by positivity]
    | inr m =>
      by_cases hnm : n = m
      · subst hnm
        have h0 : err2UnG (Sum.inr n, Sum.inr n) = 0 := by simp [err2UnG]
        rw [h0]
        exact add_nonneg (err2UnG_nonneg (Sum.inr n) t) (err2UnG_nonneg t (Sum.inr n))
      · cases t with
        | inl k =>
          simp only [err2UnG, hnm, ↓reduceIte]
          rcases le_total n m with hle | hle
          · rw [min_eq_left hle]
            linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m by positivity]
          · rw [min_eq_right hle]
            linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]
        | inr k =>
          by_cases hnk : n = k
          · subst hnk
            simp only [err2UnG, hnm, ↓reduceIte, zero_add, le_rfl]
          · by_cases hkm : k = m
            · subst hkm
              simp only [err2UnG, hnm, ↓reduceIte, add_zero, le_rfl]
            · simp only [err2UnG, hnm, hnk, hkm, ↓reduceIte]
              have hmin : min (min n k) (min k m) ≤ min n m := by omega
              rcases le_total (min n k) (min k m) with h1 | h1
              · rw [min_eq_left h1] at hmin
                linarith [err2UnG_le_of_le hmin,
                  show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ min k m by positivity]
              · rw [min_eq_right h1] at hmin
                linarith [err2UnG_le_of_le hmin,
                  show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ min n k by positivity]

private lemma err2Un_step_bound {x y : Fin 2 ⊕ ℕ} (hrel : err2UnR x y) :
    err2UnG (x, Sum.inl 0) ≤ err2UnG (x, y) := by
  cases x with
  | inl i =>
    cases y with
    | inl j => simp [err2UnG]
    | inr m => simp [err2UnG]
  | inr n =>
    cases y with
    | inl j => simp [err2UnG]
    | inr m => exact False.elim hrel

/-- **Discrepancy 2 uniqueness counterexample (Theorem 3.3)**: on
$\mathrm{Fin}\, 2 \oplus \mathbb{N}$ with the discrete topology, `err2UnG` is continuous,
satisfies global (g2)–(g3) and relation-restricted (g1)–(g3) on the nonempty symmetric relation
`err2UnR`, satisfies all five hypotheses (i)–(v) of Theorem 3.2, and has `err2UnR`-connected
(hence `err2UnR`$^s$-connected) image `Set.range err2UnS`, yet `err2UnS` has two distinct fixed
points $\mathrm{inl}\, 0$ and $\mathrm{inl}\, 1$. -/
theorem err2_uniqueness_counterexample :
    Continuous err2UnG ∧
      (∃ x y : Fin 2 ⊕ ℕ, err2UnR x y) ∧
      (∀ r u : Fin 2 ⊕ ℕ, |err2UnG (r, u)| = |err2UnG (u, r)|) ∧
      (∀ r u t : Fin 2 ⊕ ℕ, |err2UnG (r, u)| ≤ |err2UnG (r, t)| + |err2UnG (t, u)|) ∧
      IsRelRestrictedGCond err2UnR err2UnG ∧
      IsGRelComplete err2UnR err2UnG ∧
      IsMapClosed err2UnS err2UnR ∧
      (relSelfSet err2UnS err2UnR).Nonempty ∧
      IsGRelContinuous err2UnR err2UnG err2UnS ∧
      IsTopRelContraction err2UnR err2UnG err2UnS ∧
      IsRelConnected (relSymmClosure err2UnR) (Set.range err2UnS) ∧
      ∃ a b : Fin 2 ⊕ ℕ, a ∈ fixedPointSet err2UnS ∧ b ∈ fixedPointSet err2UnS ∧ a ≠ b := by
  have hsymm : ∀ r u : Fin 2 ⊕ ℕ, |err2UnG (r, u)| = |err2UnG (u, r)| := fun r u ↦ by
    rw [err2UnG_symm]
  have htri : ∀ r u t : Fin 2 ⊕ ℕ,
      |err2UnG (r, u)| ≤ |err2UnG (r, t)| + |err2UnG (t, u)| := fun r u t ↦ by
    rw [abs_of_nonneg (err2UnG_nonneg r u), abs_of_nonneg (err2UnG_nonneg r t),
      abs_of_nonneg (err2UnG_nonneg t u)]
    exact err2UnG_tri r u t
  have hgcond : IsRelRestrictedGCond err2UnR err2UnG := by
    refine ⟨?_, fun r u _ _ _ ↦ hsymm r u, fun r u t _ _ ↦ htri r u t⟩
    intro r u _ hru _ h0
    cases r with
    | inl i =>
      cases u with
      | inl j =>
        simp only [err2UnR] at hru
        subst hru; rfl
      | inr n =>
        simp only [err2UnG] at h0
        exact absurd h0 (by positivity)
    | inr n =>
      cases u with
      | inl j =>
        simp only [err2UnG] at h0
        exact absurd h0 (by positivity)
      | inr m => exact False.elim hru
  have hclosed : IsMapClosed err2UnS err2UnR := by
    intro r u hru
    cases r with
    | inl i =>
      cases u with
      | inl j => exact hru
      | inr n => trivial
    | inr n =>
      cases u with
      | inl j => trivial
      | inr m => exact False.elim hru
  have hcontr_step : ∀ ⦃μ₁ μ₂ : Fin 2 ⊕ ℕ⦄,
      err2UnR μ₁ μ₂ →
        |err2UnG (err2UnS μ₁, err2UnS μ₂)| ≤ (1 / 2 : ℝ) * |err2UnG (μ₁, μ₂)| := by
    intro μ₁ μ₂ hrel
    rw [abs_of_nonneg (err2UnG_nonneg _ _), abs_of_nonneg (err2UnG_nonneg _ _)]
    cases μ₁ with
    | inl i =>
      cases μ₂ with
      | inl j => simp [err2UnG, err2UnS]
      | inr n =>
        simp only [err2UnG, err2UnS, pow_succ']
        linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]
    | inr n =>
      cases μ₂ with
      | inl j =>
        simp only [err2UnG, err2UnS, pow_succ']
        linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]
      | inr m => exact False.elim hrel
  have hcomp : IsGRelComplete err2UnR err2UnG := by
    intro μ hpres hcauchy
    refine ⟨Sum.inl 0, ?_⟩
    rw [isGConvergent_iff]
    rw [isGCauchy_iff_forall_lt] at hcauchy
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases hcauchy ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_abs, abs_of_nonneg (err2UnG_nonneg _ _)]
    have hle := err2Un_step_bound (hpres n)
    have hstep := hN (n + 1) n (by omega) hn
    rw [abs_of_nonneg (err2UnG_nonneg _ _)] at hstep
    exact hle.trans_lt hstep
  have hrelcont : IsGRelContinuous err2UnR err2UnG err2UnS := by
    intro r μ hpres hμ
    rw [isGConvergent_iff] at hμ ⊢
    cases r with
    | inl i =>
      have hdom : Tendsto (fun n ↦ (1 / 2 : ℝ) * (|err2UnG (μ n, Sum.inl i)| +
          |err2UnG (Sum.inl i, μ (n + 1))|)) atTop (nhds 0) := by
        have h1 : Tendsto (fun n ↦ |err2UnG (μ n, Sum.inl i)| +
            |err2UnG (Sum.inl i, μ (n + 1))|) atTop (nhds 0) := by
          have hsub : Tendsto (fun n ↦ |err2UnG (μ (n + 1), Sum.inl i)|) atTop (nhds 0) :=
            hμ.comp (strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_succ_self _).tendsto_atTop
          have hsub' : Tendsto (fun n ↦ |err2UnG (Sum.inl i, μ (n + 1))|) atTop (nhds 0) := by
            refine hsub.congr fun n ↦ ?_
            rw [hsymm]
          simpa only [add_zero] using hμ.add hsub'
        simpa only [mul_zero] using h1.const_mul (1 / 2 : ℝ)
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hdom
      have heq0 : |err2UnG (err2UnS (μ n), err2UnS (Sum.inl i))| =
          err2UnG (err2UnS (μ n), Sum.inl 0) := by
        rw [abs_of_nonneg (err2UnG_nonneg _ _)]
        cases err2UnS (μ n) <;> simp [err2UnG, err2UnS]
      rw [heq0]
      have hstep1 := err2Un_step_bound (hclosed (hpres n))
      have hstep2 := hcontr_step (hpres n)
      rw [abs_of_nonneg (err2UnG_nonneg _ _)] at hstep2
      have htri_n := htri (μ n) (μ (n + 1)) (Sum.inl i)
      linarith
    | inr k =>
      exfalso
      rw [Metric.tendsto_atTop] at hμ
      rcases hμ ((1 / 2 : ℝ) ^ k) (by positivity) with ⟨N, hN⟩
      have h1 := hN N le_rfl
      have h2 := hN (N + 1) (Nat.le_succ N)
      rw [Real.dist_eq, sub_zero, abs_abs, abs_of_nonneg (err2UnG_nonneg _ _)] at h1 h2
      have hμN : μ N = Sum.inr k := by
        cases hval : μ N with
        | inl i =>
          rw [hval] at h1
          simp only [err2UnG] at h1
          linarith
        | inr m =>
          by_cases hmk : m = k
          · subst hmk; rfl
          · rw [hval] at h1
            simp only [err2UnG, hmk, ↓reduceIte] at h1
            linarith [err2UnG_le_of_le (min_le_right m k)]
      have hμN1 : μ (N + 1) = Sum.inr k := by
        cases hval : μ (N + 1) with
        | inl i =>
          rw [hval] at h2
          simp only [err2UnG] at h2
          linarith
        | inr m =>
          by_cases hmk : m = k
          · subst hmk; rfl
          · rw [hval] at h2
            simp only [err2UnG, hmk, ↓reduceIte] at h2
            linarith [err2UnG_le_of_le (min_le_right m k)]
      have hrel := hpres N
      rw [hμN, hμN1] at hrel
      exact hrel
  have hconn : IsRelConnected (relSymmClosure err2UnR) (Set.range err2UnS) := by
    rw [isRelConnected_iff_transGen]
    rintro x y _ _
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        exact Relation.TransGen.tail
          (Relation.TransGen.single
            (Or.inl (by simp [err2UnR] : err2UnR (Sum.inl i) (Sum.inr 1))))
          (Or.inl (by simp [err2UnR] : err2UnR (Sum.inr 1) (Sum.inl j)))
      | inr m =>
        exact Relation.TransGen.single (Or.inl (by simp [err2UnR]))
    | inr n =>
      cases y with
      | inl j =>
        exact Relation.TransGen.single (Or.inl (by simp [err2UnR]))
      | inr m =>
        exact Relation.TransGen.tail
          (Relation.TransGen.single
            (Or.inl (by simp [err2UnR] : err2UnR (Sum.inr n) (Sum.inl 0))))
          (Or.inl (by simp [err2UnR] : err2UnR (Sum.inl 0) (Sum.inr m)))
  exact ⟨continuous_of_discreteTopology, ⟨Sum.inl 0, Sum.inl 0, rfl⟩,
    hsymm, htri, hgcond, hcomp, hclosed, ⟨Sum.inl 0, rfl⟩, hrelcont,
    ⟨1 / 2, by norm_num, by norm_num, hcontr_step⟩, hconn,
    ⟨Sum.inl 0, Sum.inl 1, rfl, rfl, by decide⟩⟩

end Discrepancy2Uniqueness

section Discrepancies3to6

/-- **Discrepancy 3 counterexample (Example 3.5)**: re-exports `ex35S_two_fixedPoints` showing that
$S(u, a) = (u^2 / 4, a / 4)$ on $\mathbb{R}^2$ has two distinct fixed points $(0, 0)$ and
$(4, 0)$. -/
theorem err3_example35_two_fixedPoints :
    (0, 0) ∈ fixedPointSet ex35S ∧ (4, 0) ∈ fixedPointSet ex35S ∧ (0 : ℝ × ℝ) ≠ (4, 0) :=
  ex35S_two_fixedPoints

/-- Two-point real subspace $\{0, 1\} \subset \mathbb{R}$ with inherited complete metric. -/
abbrev Err4Space : Type :=
  {x : ℝ // x = 0 ∨ x = 1}

private lemma finite_err4Set : ({x : ℝ | x = 0 ∨ x = 1} : Set ℝ).Finite := by
  have heq : ({x : ℝ | x = 0 ∨ x = 1} : Set ℝ) = {0, 1} := by
    ext x
    simp
  rw [heq]
  exact Set.toFinite _

/-- Nonempty singleton relation on $\{0, 1\} \subset \mathbb{R}$ relating only $(0, 0)$. -/
def err4R (x y : Err4Space) : Prop :=
  x.1 = 0 ∧ y.1 = 0

/-- **Discrepancy 4 counterexample (Corollary 3.6)**: on $\{0, 1\} \subset \mathbb{R}$ (with
canonical complete metric), $g(x, y) = \mathrm{dist}(x, y)$ satisfies global (g1)–(g3) and
$g$-completeness, and $S = \mathrm{id}$ is a topologically $\mathcal{R}$-preserving contraction with
respect to the nonempty relation `err4R`, yet $F(S)$ has two distinct fixed points. -/
theorem err4_corollary36_counterexample :
    Continuous (fun p : Err4Space × Err4Space ↦ dist p.1 p.2) ∧
      (∃ x y : Err4Space, err4R x y) ∧
      IsGMetricCond (fun p : Err4Space × Err4Space ↦ dist p.1 p.2) ∧
      IsGComplete (fun p : Err4Space × Err4Space ↦ dist p.1 p.2) ∧
      IsTopRelContraction err4R (fun p : Err4Space × Err4Space ↦ dist p.1 p.2) id ∧
      ∃ a b : Err4Space, a ∈ fixedPointSet id ∧ b ∈ fixedPointSet id ∧ a ≠ b := by
  let x₀ : Err4Space := ⟨0, Or.inl rfl⟩
  let x₁ : Err4Space := ⟨1, Or.inr rfl⟩
  refine ⟨continuous_dist, ⟨x₀, x₀, rfl, rfl⟩, isGMetricCond_dist,
    isGComplete_dist_iff.mpr finite_err4Set.isClosed.completeSpace_coe,
    ⟨1 / 2, by norm_num, by norm_num, ?_⟩,
    ⟨x₀, x₁, rfl, rfl, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩
  rintro x y ⟨hx, hy⟩
  have hxy : x = y := Subtype.ext (hx.trans hy.symm)
  subst hxy
  simp

/-- Two-point antichain $\{(1, 0), (0, 1)\} \subset \mathbb{R}^2$ with inherited metric and
coordinatewise partial order. -/
abbrev Err5Space : Type :=
  {p : ℝ × ℝ // p = (1, 0) ∨ p = (0, 1)}

private lemma finite_err5Set : ({p : ℝ × ℝ | p = (1, 0) ∨ p = (0, 1)} : Set (ℝ × ℝ)).Finite := by
  have heq : ({p : ℝ × ℝ | p = (1, 0) ∨ p = (0, 1)} : Set (ℝ × ℝ)) = {(1, 0), (0, 1)} := by
    ext p
    simp [or_comm]
  rw [heq]
  exact Set.toFinite _

/-- **Discrepancy 5 counterexample (Corollaries 3.8 & 3.10)**: on the complete metric and partially
ordered subspace `Err5Space` $= \{(1, 0), (0, 1)\} \subset \mathbb{R}^2$ with $\mathcal{R} =
(\cdot \le \cdot)$ and $S = \mathrm{id}$, all hypotheses (i)–(v) of Corollaries 3.8 and 3.10
hold, yet $F(S)$ contains two distinct fixed points. -/
theorem err5_corollaries37_38_counterexample :
    (∃ x y : Err5Space, x ≤ y) ∧
      IsGRelComplete (· ≤ ·) (fun p : Err5Space × Err5Space ↦ dist p.1 p.2) ∧
      IsMapClosed (id : Err5Space → Err5Space) (· ≤ ·) ∧
      (relSelfSet (id : Err5Space → Err5Space) (· ≤ ·)).Nonempty ∧
      IsGRelContinuous (· ≤ ·) (fun p : Err5Space × Err5Space ↦ dist p.1 p.2) id ∧
      IsTopRelContraction (· ≤ ·) (fun p : Err5Space × Err5Space ↦ dist p.1 p.2) id ∧
      ∃ a b : Err5Space, a ∈ fixedPointSet id ∧ b ∈ fixedPointSet id ∧ a ≠ b := by
  let p₁ : Err5Space := ⟨(1, 0), Or.inl rfl⟩
  let p₂ : Err5Space := ⟨(0, 1), Or.inr rfl⟩
  have hle_eq : ∀ x y : Err5Space, x ≤ y → x = y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨h1, h2⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exfalso
      linarith
    · exfalso
      linarith
    · rfl
  refine ⟨⟨p₁, p₁, le_rfl⟩,
    (isGComplete_dist_iff.mpr finite_err5Set.isClosed.completeSpace_coe).isGRelComplete _,
    fun _ _ h ↦ h,
    ⟨p₁, (mem_relSelfSet _ _ _).mpr le_rfl⟩,
    isGRelContinuous_dist_of_continuous continuous_id,
    ⟨1 / 2, by norm_num, by norm_num, fun x y hxy ↦ ?_⟩,
    ⟨p₁, p₂, rfl, rfl, fun h ↦ by
      have := congrArg (fun q : Err5Space ↦ q.1.1) h
      simp [p₁, p₂] at this⟩⟩
  rw [hle_eq x y hxy]
  simp

/-- Unsigned supremum functional $g(q_1, q_2) = \sup_{t \in [0, 1]} (q_1(t) - q_2(t))$ from
Section 4 (line 489) on $C([0, 1], \mathbb{R})$. -/
noncomputable def err6GRaw
    (p : C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ)) : ℝ :=
  sSup (Set.range fun t : Set.Icc (0 : ℝ) 1 ↦ p.1 t - p.2 t)

private lemma err6GRaw_zero_id :
    err6GRaw (0, ⟨fun t ↦ t.1, continuous_subtype_val⟩) = 0 := by
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    simp only [ContinuousMap.zero_apply, ContinuousMap.coe_mk, zero_sub]
    linarith [t.2.1]
  · have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 ↦
        (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) t -
          (⟨fun s ↦ s.1, continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)) t) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨t, rfl⟩
      simp only [ContinuousMap.zero_apply, ContinuousMap.coe_mk, zero_sub]
      linarith [t.2.1]
    exact le_csSup hbdd ⟨t₀, by simp [t₀]⟩

/-- **Discrepancy 6 counterexample (Section 4, line 489)**: on $C([0, 1], \mathbb{R})$ with
$q_1 \le q_2$, `err6GRaw` fails `IsRelRestrictedGCond` (and hence `IsGMetricCond`) via (g1) on
the $\mathcal{R}$-related functions $q_1(t) = 0 \le t = q_2(t)$. -/
theorem err6_not_isRelRestrictedGCond :
    ¬ IsRelRestrictedGCond (· ≤ ·) err6GRaw ∧ ¬ IsGMetricCond err6GRaw := by
  let q₁ : C(Set.Icc (0 : ℝ) 1, ℝ) := 0
  let q₂ : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ t.1, continuous_subtype_val⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hrel : q₁ ≤ q₂ := fun t ↦ t.2.1
  have hne : q₁ ≠ q₂ := by
    intro h
    have := DFunLike.congr_fun h t₁
    simp [q₁, q₂, t₁] at this
  have hraw12 : err6GRaw (q₁, q₂) = 0 := err6GRaw_zero_id
  have hnot_rel : ¬ IsRelRestrictedGCond (· ≤ ·) err6GRaw := by
    intro hcond
    exact hne (hcond.1 q₁ q₂ q₂ hrel le_rfl hraw12)
  exact ⟨hnot_rel, fun hg ↦ hnot_rel (hg.isRelRestrictedGCond _)⟩

/-- Explicit failure of symmetry (g2) for `err6GRaw` on $\mathcal{R}$-related functions
$q_1(t) = 0 \le t = q_2(t)$: `err6GRaw (q₁, q₂) = 0` while `err6GRaw (q₂, q₁) = 1`. -/
theorem err6_not_symm :
    ∃ q₁ q₂ : C(Set.Icc (0 : ℝ) 1, ℝ),
      q₁ ≤ q₂ ∧ err6GRaw (q₁, q₂) = 0 ∧ err6GRaw (q₂, q₁) = 1 ∧
        |err6GRaw (q₁, q₂)| ≠ |err6GRaw (q₂, q₁)| := by
  let q₁ : C(Set.Icc (0 : ℝ) 1, ℝ) := 0
  let q₂ : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ t.1, continuous_subtype_val⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hrel : q₁ ≤ q₂ := fun t ↦ t.2.1
  have hraw12 : err6GRaw (q₁, q₂) = 0 := err6GRaw_zero_id
  have hraw21 : err6GRaw (q₂, q₁) = 1 := by
    apply le_antisymm
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨t, rfl⟩
      simp only [q₁, q₂, ContinuousMap.zero_apply, ContinuousMap.coe_mk, sub_zero]
      exact t.2.2
    · have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 ↦ q₂ t - q₁ t) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨t, rfl⟩
        simp only [q₁, q₂, ContinuousMap.zero_apply, ContinuousMap.coe_mk, sub_zero]
        exact t.2.2
      exact le_csSup hbdd ⟨t₁, by simp [q₁, q₂, t₁]⟩
  refine ⟨q₁, q₂, hrel, hraw12, hraw21, ?_⟩
  rw [hraw12, hraw21]
  norm_num

end Discrepancies3to6

end Papers.arxiv_2509_10497
