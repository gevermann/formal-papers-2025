module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek S Borkar, S Sowmya, Raghavendra
   Tripathi, "Small noise limits of Markov chains and the PageRank", arXiv:2503.05137,
   https://arxiv.org/abs/2503.05137v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.OcinneidePerturbation
public import PaperLib.Probability.MarkovChain.Unichain

/-!
# Counterexamples to Over-Broad Statements in arXiv:2503.05137v2

This module formalizes six explicit finite-state Markov chain counterexamples demonstrating exact
hypotheses required for the small-noise PageRank and general perturbation results of Borkar,
Sowmya, and Tripathi (`arXiv:2503.05137v2`):

1. **Counterexample 1a (`erratum_thmMain_unequalClasses`)**: A $3$-state reducible chain with two
   closed communicating classes $\{0\}$ and $\{1, 2\}$ of unequal sizes and no transient states,
   whose uniform perturbation $P_\varepsilon = (1 - \varepsilon) P + \frac{\varepsilon}{3} J$ has
   stationary distribution $(1/3, 1/3, 1/3)$ for all $\varepsilon \in (0, 1)$, converging to
   $(1/3, 1/3, 1/3)$ rather than $(1/2, 1/4, 1/4)$ (class masses $1/3, 2/3$ rather than
   $1/2, 1/2$), while its rooted arborescence weight sum equals $\varepsilon(2 - \varepsilon)/3$
   at both root $0$ and root $1$ rather than the Section 3 display values
   $(2/3)\varepsilon(1 - \varepsilon)$ at root $0$ and $(1/3)\varepsilon(1 - \varepsilon)$ at
   root $1$.
2. **Counterexample 1b (`erratum_thmMain_transientAsymmetry`)**: A $3$-state reducible chain whose
   closed communicating classes $\{0\}$ and $\{1\}$ both have cardinality $1$ while transient
   state $2$ jumps to $0$, whose uniform perturbation has stationary distribution
   $(2/3 - \varepsilon/3, 1/3, \varepsilon/3) \to (2/3, 1/3, 0)$ rather than $(1/2, 1/2, 0)$.
3. **Counterexample 2a (`erratum_thmGeneral_unweightedGamma`)**: A $4$-state chain with two closed
   classes $\{0, 1\}$ and $\{2, 3\}$ of equal cardinality $2$ and a non-block-constant perturbation
   $Q$ whose unweighted block average $\Gamma_Q$ has all entries $1/2$ (stationary $(1/2, 1/2)$),
   whereas $P_\varepsilon = (1 - \varepsilon) P + \varepsilon Q$ has stationary distribution
   $\bigl((2+\varepsilon)(1-\varepsilon), (1-\varepsilon)^2, (2+\varepsilon)^2,
   (2+\varepsilon)(1-\varepsilon)\bigr)/9 \to (2/9, 1/9, 4/9, 2/9)$ (class masses $1/3, 2/3$
   rather than $1/2, 1/2$).
4. **Counterexample 2b (`erratum_remark_irreducible_and_stochastic_transient`)**: On $3$ states with
   transient state $2$, an irreducible $\Gamma_{Q_1}$ whose perturbation
   $(1 - \varepsilon) P + \varepsilon Q_1$ is reducible for all $\varepsilon \in (0, 1)$, and a
   row-stochastic $Q_2$ for which $\Gamma_{Q_2}$ fails to be row-stochastic.
5. **Counterexample 2c (`erratum_sec5_skeletonProduct_identity`)**: On $4$ states partitioned into
   $\{0, 1\}, \{2\}, \{3\}$, failure of the Section 4 skeleton-product identity
   $|h|_\Gamma = \sum (\prod |C_k|)^{-1} \prod Q(x_u, x_v)$ on a $3$-vertex star arborescence.
6. **Counterexample 3 (`erratum_example2_bradleyTerry_star`)**: On $3$ states with node weights
   $(2, 1, 1)$, the node-weighted Bradley--Terry chain has stationary distribution
   $(2/5, 3/10, 3/10)$, whereas the unadjusted leaf-product formula yields $(6, 6, 6)$,
   normalizing to $(1/3, 1/3, 1/3)$.

## Main declarations

* `erratum_thmMain_unequalClasses`
* `erratum_thmMain_transientAsymmetry`
* `erratum_thmGeneral_unweightedGamma`
* `erratum_remark_irreducible_and_stochastic_transient`
* `erratum_sec5_skeletonProduct_identity`
* `erratum_example2_bradleyTerry_star`

## Source correspondence

Formalizes counterexamples to literal statements in `main-2.tex`:
Section 2 Theorem 2.2, Section 3 Proposition 3.1,
Section 2 Theorem 2.3 and Remark 2.4, Section 4 Proposition 4.1 and skeleton-product identity,
and Section 5 Example 5.2.

## Formalization Notes

All six counterexamples in this module are formally verified counterexamples to the corresponding
unqualified statements in `arXiv:2503.05137v2`.
-/

public section

open scoped BigOperators Matrix Topology
open Filter Finset ProbabilityTheory

namespace Papers.arxiv_2503_05137

/-! ### Shared Helper Lemmas -/

section Helpers

private lemma tendsto_nhdsWithin_Ioi_of_eq_on_Ioo {f g : ℝ → ℝ}
    (hfg : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, f ε = g ε) (hg : ContinuousAt g 0) :
    Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (g 0)) := by
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT zero_lt_one
  exact hg.continuousWithinAt.tendsto.congr'
    (eventuallyEq_of_mem hmem (fun ε hε ↦ (hfg ε hε).symm))

private lemma not_isIrreducible_of_zero_col {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (i₀ j₀ : Fin n) (hcol : ∀ i : Fin n, M i j₀ = 0) :
    ¬ M.IsIrreducible := by
  intro hIrr
  obtain ⟨m, hm, hpos⟩ := hIrr.hasAccess i₀ j₀
  have hzero : ∀ k : ℕ, 1 ≤ k → ∀ i : Fin n, (M ^ k) i j₀ = 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k _ =>
      intro i
      rw [pow_succ, Matrix.mul_apply]
      exact sum_eq_zero fun l _ ↦ by rw [hcol l, mul_zero]
  linarith [hzero m hm i₀]

private lemma isIrreducible_of_pos_entries {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hpos : ∀ i j : Fin n, 0 < M i j) : M.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (fun i j ↦ (hpos i j).le)]
  exact fun i j ↦ ⟨1, Nat.one_pos, by simpa using hpos i j⟩

private lemma isInArborescence_fin3_iff (r : Fin 3) (f : Fin 3 → Fin 3) :
    Matrix.IsInArborescence r f ↔ f r = r ∧ ∀ x : Fin 3, f x = r ∨ f (f x) = r := by
  refine ⟨fun ⟨hfr, hreach⟩ ↦ ⟨hfr, fun x ↦ ?_⟩, fun ⟨hfr, h2⟩ ↦ ⟨hfr, fun x ↦ ?_⟩⟩
  · by_cases hxr : x = r
    · left; rw [hxr, hfr]
    · by_cases hfxr : f x = r
      · left; exact hfxr
      · right
        have hfxx : f x ≠ x := Matrix.IsInArborescence.ne_self_of_ne ⟨hfr, hreach⟩ hxr
        by_cases hffr : f (f x) = r
        · exact hffr
        · exfalso
          have hffx : f (f x) ≠ f x :=
            Matrix.IsInArborescence.ne_self_of_ne ⟨hfr, hreach⟩ hfxr
          have hff_eq : f (f x) = x := by
            have hr3 := r.isLt
            have hx3 := x.isLt
            have hfx3 := (f x).isLt
            have hffx3 := (f (f x)).isLt
            have h1 := Fin.val_ne_of_ne hxr
            have h2' := Fin.val_ne_of_ne hfxr
            have h3 := Fin.val_ne_of_ne hfxx
            have h4 := Fin.val_ne_of_ne hffr
            have h5 := Fin.val_ne_of_ne hffx
            exact Fin.ext (by omega)
          have heven_odd : ∀ k : ℕ, f^[k] x = x ∨ f^[k] x = f x := by
            intro k
            induction k with
            | zero => left; rfl
            | succ k ih =>
              rw [Function.iterate_succ_apply']
              rcases ih with hk | hk <;> rw [hk]
              · right; rfl
              · left; exact hff_eq
          obtain ⟨k, hk⟩ := hreach x
          rcases heven_odd k with hk1 | hk2
          · exact hxr (hk1.symm.trans hk)
          · exact hfxr (hk2.symm.trans hk)
  · rcases h2 x with hx1 | hx2
    · exact ⟨1, hx1⟩
    · exact ⟨2, hx2⟩

private def fin3ArbFun (r : Fin 3) (k : Fin 3) : Fin 3 → Fin 3 :=
  match r, k with
  | 0, 0 => fun x ↦ match x with | 0 => 0 | 1 => 0 | 2 => 0
  | 0, 1 => fun x ↦ match x with | 0 => 0 | 1 => 0 | 2 => 1
  | 0, 2 => fun x ↦ match x with | 0 => 0 | 1 => 2 | 2 => 0
  | 1, 0 => fun x ↦ match x with | 0 => 1 | 1 => 1 | 2 => 1
  | 1, 1 => fun x ↦ match x with | 0 => 1 | 1 => 1 | 2 => 0
  | 1, 2 => fun x ↦ match x with | 0 => 2 | 1 => 1 | 2 => 1
  | 2, 0 => fun x ↦ match x with | 0 => 2 | 1 => 2 | 2 => 2
  | 2, 1 => fun x ↦ match x with | 0 => 2 | 1 => 0 | 2 => 2
  | 2, 2 => fun x ↦ match x with | 0 => 1 | 1 => 2 | 2 => 2

private lemma isInArborescence_fin3ArbFun (r k : Fin 3) :
    Matrix.IsInArborescence r (fin3ArbFun r k) := by
  rw [isInArborescence_fin3_iff]
  fin_cases r <;> fin_cases k <;> decide

private def fin3ArbIndex (r : Fin 3) (f : Fin 3 → Fin 3) : Fin 3 :=
  match r with
  | 0 => if f 1 = 0 then (if f 2 = 0 then 0 else 1) else 2
  | 1 => if f 2 = 1 then (if f 0 = 1 then 0 else 2) else 1
  | 2 => if f 0 = 2 then (if f 1 = 2 then 0 else 1) else 2

private def fin3ArbEquiv (r : Fin 3) :
    {f : Fin 3 → Fin 3 // Matrix.IsInArborescence r f} ≃ Fin 3 where
  toFun f := fin3ArbIndex r f.1
  invFun k := ⟨fin3ArbFun r k, isInArborescence_fin3ArbFun r k⟩
  left_inv := by
    rintro ⟨f, hf⟩
    rw [isInArborescence_fin3_iff] at hf
    rcases hf with ⟨hfr, h2⟩
    apply Subtype.ext
    ext x
    rcases r with ⟨r, hr⟩
    interval_cases r
    · have h0 : f 0 = 0 := hfr
      have h1 : f 1 = 0 ∨ f (f 1) = 0 := h2 1
      have h2' : f 2 = 0 ∨ f (f 2) = 0 := h2 2
      rcases h1' : f 1 with ⟨a, ha⟩
      rcases h2'' : f 2 with ⟨b, hb⟩
      rcases x with ⟨x, hx⟩
      interval_cases a <;> interval_cases b <;> interval_cases x <;>
        simp_all [fin3ArbIndex, fin3ArbFun]
    · have h1 : f 1 = 1 := hfr
      have h0 : f 0 = 1 ∨ f (f 0) = 1 := h2 0
      have h2' : f 2 = 1 ∨ f (f 2) = 1 := h2 2
      rcases h0' : f 0 with ⟨a, ha⟩
      rcases h2'' : f 2 with ⟨b, hb⟩
      rcases x with ⟨x, hx⟩
      interval_cases a <;> interval_cases b <;> interval_cases x <;>
        simp_all [fin3ArbIndex, fin3ArbFun]
    · have h2' : f 2 = 2 := hfr
      have h0 : f 0 = 2 ∨ f (f 0) = 2 := h2 0
      have h1 : f 1 = 2 ∨ f (f 1) = 2 := h2 1
      rcases h0' : f 0 with ⟨a, ha⟩
      rcases h1' : f 1 with ⟨b, hb⟩
      rcases x with ⟨x, hx⟩
      interval_cases a <;> interval_cases b <;> interval_cases x <;>
        simp_all [fin3ArbIndex, fin3ArbFun]
  right_inv k := by
    fin_cases r <;> fin_cases k <;> decide

end Helpers

/-! ### Counterexample 1a: Unequal Closed Communicating Class Sizes (Theorem 2.2 & Prop. 3.1) -/

section Counterexample1a

/-- Transition matrix $P$ on `Fin 3` with closed classes $\{0\}$ and $\{1, 2\}$ of sizes $1$
and $2$. -/
def cex1aP : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then (if j = 2 then 1 else 0)
    else (if j = 1 then 1 else 0)

@[simp]
private lemma cex1aP_apply (i j : Fin 3) :
    cex1aP i j =
      if i = 0 then (if j = 0 then 1 else 0)
      else if i = 1 then (if j = 2 then 1 else 0)
      else (if j = 1 then 1 else 0) := rfl

/-- `cex1aP` is row-stochastic. -/
theorem isStochasticMatrix_cex1aP : IsStochasticMatrix cex1aP := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_three]

private lemma cex1aP_pow_zero_col {n : ℕ} (hn : 1 ≤ n) (j : Fin 3) (hj : j ≠ 0) :
    (cex1aP ^ n) 0 j = 0 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_three]
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · fin_cases j <;> simp_all
    · have h01 : (cex1aP ^ n) 0 1 = 0 := ih hn' 1 (by decide)
      have h02 : (cex1aP ^ n) 0 2 = 0 := ih hn' 2 (by decide)
      fin_cases j <;> simp_all

/-- `cex1aP` is reducible because state `0` cannot reach state `1`. -/
theorem not_isIrreducible_cex1aP : ¬ cex1aP.IsIrreducible := by
  intro hIrr
  obtain ⟨m, hm, hpos⟩ := hIrr.hasAccess 0 1
  linarith [cex1aP_pow_zero_col hm 1 (by decide)]

private lemma cex1aP_pow_nonzero_to_zero {n : ℕ} (hn : 1 ≤ n) (i : Fin 3) (hi : i ≠ 0) :
    (cex1aP ^ n) i 0 = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_three]
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · fin_cases i <;> simp_all
    · have h10 : (cex1aP ^ n) 1 0 = 0 := ih hn' 1 (by decide)
      have h20 : (cex1aP ^ n) 2 0 = 0 := ih hn' 2 (by decide)
      fin_cases i <;> simp_all

/-- The communicating class of `0` in `cex1aP` is `{0}` and is closed. -/
theorem cex1aP_closedClass_zero :
    {z : Fin 3 | (∃ m : ℕ, 0 < (cex1aP ^ m) 0 z) ∧ (∃ n : ℕ, 0 < (cex1aP ^ n) z 0)} =
      ({0} : Set (Fin 3)) ∧
    (∀ x ∈ ({0} : Set (Fin 3)), ∀ z ∉ ({0} : Set (Fin 3)), cex1aP x z = 0) := by
  refine ⟨?_, fun x hx z hz ↦ ?_⟩
  · ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 := by omega
    · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩
    · refine ⟨fun ⟨⟨m, hm⟩, _⟩ ↦ ?_, fun h ↦ absurd h (by decide)⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm'
      · simp at hm
      · linarith [cex1aP_pow_zero_col hm' 1 (by decide)]
    · refine ⟨fun ⟨⟨m, hm⟩, _⟩ ↦ ?_, fun h ↦ absurd h (by decide)⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm'
      · simp at hm
      · linarith [cex1aP_pow_zero_col hm' 2 (by decide)]
  · fin_cases x <;> fin_cases z <;> simp_all

/-- The communicating class of `1` in `cex1aP` is `{1, 2}` and is closed. -/
theorem cex1aP_closedClass_one :
    {z : Fin 3 | (∃ m : ℕ, 0 < (cex1aP ^ m) 1 z) ∧ (∃ n : ℕ, 0 < (cex1aP ^ n) z 1)} =
      ({1, 2} : Set (Fin 3)) ∧
    (∀ x ∈ ({1, 2} : Set (Fin 3)), ∀ z ∉ ({1, 2} : Set (Fin 3)), cex1aP x z = 0) := by
  refine ⟨?_, fun x hx z hz ↦ ?_⟩
  · ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 := by omega
    · refine ⟨fun ⟨⟨m, hm⟩, _⟩ ↦ ?_, fun h ↦ by rcases h with h | h <;> exact absurd h (by decide)⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm'
      · simp at hm
      · linarith [cex1aP_pow_nonzero_to_zero hm' 1 (by decide)]
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩⟩
  · fin_cases x <;> fin_cases z <;> simp_all

/-- Stationary distribution supported on `{0}` is `(1, 0, 0)`, and on `{1, 2}` is `(0, 1/2, 1/2)`.
-/
theorem cex1aP_class_stationary :
    let π₀ : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let π₁ : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else 1 / 2
    IsProbDist π₀ ∧ IsStationaryMeasure cex1aP π₀ ∧
      (∀ ν, IsProbDist ν → IsStationaryMeasure cex1aP ν → ν 1 = 0 → ν 2 = 0 → ν = π₀) ∧
    IsProbDist π₁ ∧ IsStationaryMeasure cex1aP π₁ ∧
      (∀ ν, IsProbDist ν → IsStationaryMeasure cex1aP ν → ν 0 = 0 → ν = π₁) := by
  intro π₀ π₁
  refine ⟨⟨fun i ↦ by fin_cases i <;> dsimp [π₀] <;> norm_num,
      by norm_num [π₀, Fin.sum_univ_three]⟩,
    ?_, fun ν hνp _ h1 h2 ↦ ?_,
    ⟨fun i ↦ by fin_cases i <;> dsimp [π₁] <;> norm_num,
      by norm_num [π₁, Fin.sum_univ_three]⟩,
    ?_, fun ν hνp hνs h0 ↦ ?_⟩
  · ext j; fin_cases j <;> norm_num [π₀, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  · have hsum := hνp.sum_eq_one
    rw [Fin.sum_univ_three, h1, h2, add_zero, add_zero] at hsum
    ext i; fin_cases i <;> simp [π₀, hsum, h1, h2]
  · ext j; fin_cases j <;> norm_num [π₁, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  · have hsum := hνp.sum_eq_one
    rw [Fin.sum_univ_three, h0, zero_add] at hsum
    have hcol1 := congrFun hνs 1
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Fin.isValue, cex1aP_apply] at hcol1
    norm_num at hcol1
    ext i; fin_cases i
    · exact h0
    · simp [π₁]; linarith
    · simp [π₁]; linarith

/-- Uniform PageRank perturbation $P_\varepsilon = (1 - \varepsilon) P + \frac{\varepsilon}{3} J$
for `cex1aP`. -/
noncomputable def cex1aPert (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 - ε) • cex1aP + (ε / 3) • Matrix.of (fun _ _ : Fin 3 ↦ (1 : ℝ))

@[simp]
private lemma cex1aPert_apply (ε : ℝ) (i j : Fin 3) :
    cex1aPert ε i j = (1 - ε) * cex1aP i j + ε / 3 := by
  simp [cex1aPert]

/-- For every $\varepsilon \in (0, 1)$, `cex1aPert ε` is row-stochastic and irreducible (hence
unichain). -/
theorem isStochasticMatrix_cex1aPert {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsStochasticMatrix (cex1aPert ε) := by
  rcases hε with ⟨h0, h1⟩
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · have hnn : 0 ≤ cex1aP i j := isStochasticMatrix_cex1aP.nonneg i j
    simp only [cex1aPert_apply]
    nlinarith
  · simp only [cex1aPert_apply, Fin.sum_univ_three]
    fin_cases i <;> norm_num <;> linarith

theorem isIrreducible_cex1aPert {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (cex1aPert ε).IsIrreducible := by
  rcases hε with ⟨h0, h1⟩
  refine isIrreducible_of_pos_entries fun i j ↦ ?_
  have hnn : 0 ≤ cex1aP i j := isStochasticMatrix_cex1aP.nonneg i j
  simp only [cex1aPert_apply]
  nlinarith

theorem isUnichain_cex1aPert {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (cex1aPert ε).IsUnichain :=
  (isIrreducible_cex1aPert hε).isUnichain (isStochasticMatrix_cex1aPert hε)

/-- For every $\varepsilon \in (0, 1)$, the unique stationary distribution of `cex1aPert ε` is the
uniform distribution $(1/3, 1/3, 1/3)$. -/
theorem stationary_cex1aPert {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (isUnichain_cex1aPert hε).stationary = fun _ : Fin 3 ↦ (1 / 3 : ℝ) := by
  symm
  refine (isUnichain_cex1aPert hε).eq_stationary ?_ ?_
  · exact ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_three]⟩
  · ext j
    fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> ring

/-- Exact rooted arborescence weight sum at state `0` for `cex1aPert ε`. -/
theorem treeWeightSum_cex1aPert_zero (ε : ℝ) :
    (cex1aPert ε).treeWeightSum 0 = ε * (2 - ε) / 3 := by
  classical
  rw [Matrix.treeWeightSum_def]
  have hsum :
      (∑ f : {f : Fin 3 → Fin 3 // Matrix.IsInArborescence (0 : Fin 3) f},
        Matrix.arborescenceWeight (cex1aPert ε) 0 f.1) =
      ∑ k : Fin 3, Matrix.arborescenceWeight (cex1aPert ε) 0 (fin3ArbFun 0 k) :=
    Fintype.sum_equiv (fin3ArbEquiv 0)
      (fun f ↦ Matrix.arborescenceWeight (cex1aPert ε) 0 f.1)
      (fun k ↦ Matrix.arborescenceWeight (cex1aPert ε) 0 (fin3ArbFun 0 k))
      fun ⟨f, hf⟩ ↦ by
        congr 1
        exact congrArg Subtype.val ((fin3ArbEquiv 0).left_inv ⟨f, hf⟩).symm
  rw [hsum, Fin.sum_univ_three]
  have herase : (univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
  simp only [Matrix.arborescenceWeight_def, herase]
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rw [prod_pair h12, prod_pair h12, prod_pair h12]
  simp only [fin3ArbFun, cex1aPert_apply, cex1aP_apply]
  norm_num
  ring

/-- Exact rooted arborescence weight sum at state `1` for `cex1aPert ε`. -/
theorem treeWeightSum_cex1aPert_one (ε : ℝ) :
    (cex1aPert ε).treeWeightSum 1 = ε * (2 - ε) / 3 := by
  classical
  rw [Matrix.treeWeightSum_def]
  have hsum :
      (∑ f : {f : Fin 3 → Fin 3 // Matrix.IsInArborescence (1 : Fin 3) f},
        Matrix.arborescenceWeight (cex1aPert ε) 1 f.1) =
      ∑ k : Fin 3, Matrix.arborescenceWeight (cex1aPert ε) 1 (fin3ArbFun 1 k) :=
    Fintype.sum_equiv (fin3ArbEquiv 1)
      (fun f ↦ Matrix.arborescenceWeight (cex1aPert ε) 1 f.1)
      (fun k ↦ Matrix.arborescenceWeight (cex1aPert ε) 1 (fin3ArbFun 1 k))
      fun ⟨f, hf⟩ ↦ by
        congr 1
        exact congrArg Subtype.val ((fin3ArbEquiv 1).left_inv ⟨f, hf⟩).symm
  rw [hsum, Fin.sum_univ_three]
  have herase : (univ.erase (1 : Fin 3) : Finset (Fin 3)) = {0, 2} := by decide
  simp only [Matrix.arborescenceWeight_def, herase]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  rw [prod_pair h02, prod_pair h02, prod_pair h02]
  simp only [fin3ArbFun, cex1aPert_apply, cex1aP_apply]
  norm_num
  ring

/-- **Counterexample 1a** (disproving literal Theorem 2.2 and Proposition 3.1 of
`arXiv:2503.05137v2` when closed communicating classes have unequal cardinalities). -/
theorem erratum_thmMain_unequalClasses :
    IsStochasticMatrix cex1aP ∧
    ¬ cex1aP.IsIrreducible ∧
    (∀ i : Fin 3, i ∈ ({0} : Set (Fin 3)) ∨ i ∈ ({1, 2} : Set (Fin 3))) ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      IsStochasticMatrix (cex1aPert ε) ∧ (cex1aPert ε).IsIrreducible) ∧
    Tendsto
      (fun ε ↦ if h : ε ∈ Set.Ioo (0 : ℝ) 1 then (isUnichain_cex1aPert h).stationary 0 else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 / 3)) ∧
    Tendsto
      (fun ε ↦ if h : ε ∈ Set.Ioo (0 : ℝ) 1 then
        (isUnichain_cex1aPert h).stationary 1 + (isUnichain_cex1aPert h).stationary 2 else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (2 / 3)) ∧
    (1 / 3 : ℝ) ≠ 1 / 2 ∧
    (2 / 3 : ℝ) ≠ 1 / 2 ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (cex1aPert ε).treeWeightSum 0 = ε * (2 - ε) / 3 ∧
      (cex1aPert ε).treeWeightSum 0 ≠ 2 * ε * (1 - ε) / 3 ∧
      (cex1aPert ε).treeWeightSum 1 = ε * (2 - ε) / 3 ∧
      (cex1aPert ε).treeWeightSum 1 ≠ ε * (1 - ε) / 3) := by
  refine ⟨isStochasticMatrix_cex1aP, not_isIrreducible_cex1aP,
    fun i ↦ by fin_cases i <;> simp,
    fun ε hε ↦ ⟨isStochasticMatrix_cex1aPert hε, isIrreducible_cex1aPert hε⟩,
    ?_, ?_, by norm_num, by norm_num, fun ε hε ↦ ?_⟩
  · refine tendsto_nhdsWithin_Ioi_of_eq_on_Ioo
      (f := fun ε ↦ if h : ε ∈ Set.Ioo (0 : ℝ) 1 then (isUnichain_cex1aPert h).stationary 0 else 0)
      (g := fun _ ↦ (1 / 3 : ℝ)) (fun ε hε ↦ ?_) continuousAt_const
    split_ifs
    rw [stationary_cex1aPert hε]
  · refine tendsto_nhdsWithin_Ioi_of_eq_on_Ioo
      (f := fun ε ↦ if h : ε ∈ Set.Ioo (0 : ℝ) 1 then
        (isUnichain_cex1aPert h).stationary 1 + (isUnichain_cex1aPert h).stationary 2 else 0)
      (g := fun _ ↦ (2 / 3 : ℝ)) (fun ε hε ↦ ?_) continuousAt_const
    split_ifs
    rw [stationary_cex1aPert hε]
    norm_num
  · rw [treeWeightSum_cex1aPert_zero, treeWeightSum_cex1aPert_one]
    rcases hε with ⟨h0, _⟩
    refine ⟨rfl, fun heq ↦ ?_, rfl, fun heq ↦ ?_⟩
    · nlinarith
    · linarith

end Counterexample1a

/-! ### Counterexample 1b: Equal Class Sizes with Transient States (Theorem 2.2) -/

section Counterexample1b

/-- Transition matrix $P$ on `Fin 3` with two singleton closed classes $\{0\}$ and $\{1\}$ and
transient state `2` jumping deterministically to `0`. -/
def cex1bP : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then (if j = 1 then 1 else 0)
    else (if j = 0 then 1 else 0)

@[simp]
private lemma cex1bP_apply (i j : Fin 3) :
    cex1bP i j =
      if i = 0 then (if j = 0 then 1 else 0)
      else if i = 1 then (if j = 1 then 1 else 0)
      else (if j = 0 then 1 else 0) := rfl

/-- `cex1bP` is row-stochastic and reducible. -/
theorem isStochasticMatrix_cex1bP : IsStochasticMatrix cex1bP := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_three]

theorem not_isIrreducible_cex1bP : ¬ cex1bP.IsIrreducible := by
  refine not_isIrreducible_of_zero_col 0 2 fun i ↦ ?_
  fin_cases i <;> norm_num

private lemma cex1bP_pow_zero_ne {n : ℕ} (hn : 1 ≤ n) (j : Fin 3) (hj : j ≠ 0) :
    (cex1bP ^ n) 0 j = 0 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_three]
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · fin_cases j <;> simp_all
    · have h01 : (cex1bP ^ n) 0 1 = 0 := ih hn' 1 (by decide)
      have h02 : (cex1bP ^ n) 0 2 = 0 := ih hn' 2 (by decide)
      fin_cases j <;> simp_all

private lemma cex1bP_pow_one_ne {n : ℕ} (hn : 1 ≤ n) (j : Fin 3) (hj : j ≠ 1) :
    (cex1bP ^ n) 1 j = 0 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_three]
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · fin_cases j <;> simp_all
    · have h10 : (cex1bP ^ n) 1 0 = 0 := ih hn' 0 (by decide)
      have h12 : (cex1bP ^ n) 1 2 = 0 := ih hn' 2 (by decide)
      fin_cases j <;> simp_all

/-- In `cex1bP`, `{0}` and `{1}` are closed communicating classes of cardinality `1`, while state
`2` is transient (`(cex1bP ^ n) 2 2 = 0` for all `n ≥ 1`). -/
theorem cex1bP_classes_and_transient :
    ({z : Fin 3 | (∃ m : ℕ, 0 < (cex1bP ^ m) 0 z) ∧ (∃ n : ℕ, 0 < (cex1bP ^ n) z 0)} =
      ({0} : Set (Fin 3)) ∧
    (∀ x ∈ ({0} : Set (Fin 3)), ∀ z ∉ ({0} : Set (Fin 3)), cex1bP x z = 0)) ∧
    ({z : Fin 3 | (∃ m : ℕ, 0 < (cex1bP ^ m) 1 z) ∧ (∃ n : ℕ, 0 < (cex1bP ^ n) z 1)} =
      ({1} : Set (Fin 3)) ∧
    (∀ x ∈ ({1} : Set (Fin 3)), ∀ z ∉ ({1} : Set (Fin 3)), cex1bP x z = 0)) ∧
    (∀ n : ℕ, 1 ≤ n → (cex1bP ^ n) 2 2 = 0) := by
  refine ⟨⟨?_, fun x hx z hz ↦ ?_⟩, ⟨?_, fun x hx z hz ↦ ?_⟩, fun n hn ↦ ?_⟩
  · ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 := by omega
    · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩
    · refine ⟨fun ⟨⟨m, hm⟩, _⟩ ↦ ?_, fun h ↦ absurd h (by decide)⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm'
      · simp at hm
      · linarith [cex1bP_pow_zero_ne hm' 1 (by decide)]
    · refine ⟨fun ⟨⟨m, hm⟩, _⟩ ↦ ?_, fun h ↦ absurd h (by decide)⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm'
      · simp at hm
      · linarith [cex1bP_pow_zero_ne hm' 2 (by decide)]
  · fin_cases x <;> fin_cases z <;> simp_all
  · ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 := by omega
    · refine ⟨fun ⟨⟨m, hm⟩, _⟩ ↦ ?_, fun h ↦ absurd h (by decide)⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm'
      · simp at hm
      · linarith [cex1bP_pow_one_ne hm' 0 (by decide)]
    · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩
    · refine ⟨fun ⟨⟨m, hm⟩, _⟩ ↦ ?_, fun h ↦ absurd h (by decide)⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm'
      · simp at hm
      · linarith [cex1bP_pow_one_ne hm' 2 (by decide)]
  · fin_cases x <;> fin_cases z <;> simp_all
  · induction n with
    | zero => omega
    | succ n _ =>
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num

/-- Uniform PageRank perturbation $P_\varepsilon = (1 - \varepsilon) P + \frac{\varepsilon}{3} J$
for `cex1bP`. -/
noncomputable def cex1bPert (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 - ε) • cex1bP + (ε / 3) • Matrix.of (fun _ _ : Fin 3 ↦ (1 : ℝ))

@[simp]
private lemma cex1bPert_apply (ε : ℝ) (i j : Fin 3) :
    cex1bPert ε i j = (1 - ε) * cex1bP i j + ε / 3 := by
  simp [cex1bPert]

theorem isStochasticMatrix_cex1bPert {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsStochasticMatrix (cex1bPert ε) := by
  rcases hε with ⟨h0, h1⟩
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · have hnn : 0 ≤ cex1bP i j := isStochasticMatrix_cex1bP.nonneg i j
    simp only [cex1bPert_apply]
    nlinarith
  · simp only [cex1bPert_apply, Fin.sum_univ_three]
    fin_cases i <;> norm_num <;> linarith

theorem isIrreducible_cex1bPert {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (cex1bPert ε).IsIrreducible := by
  rcases hε with ⟨h0, h1⟩
  refine isIrreducible_of_pos_entries fun i j ↦ ?_
  have hnn : 0 ≤ cex1bP i j := isStochasticMatrix_cex1bP.nonneg i j
  simp only [cex1bPert_apply]
  nlinarith

theorem isUnichain_cex1bPert {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (cex1bPert ε).IsUnichain :=
  (isIrreducible_cex1bPert hε).isUnichain (isStochasticMatrix_cex1bPert hε)

/-- Exact stationary distribution $(2/3 - \varepsilon/3, 1/3, \varepsilon/3)$ for `cex1bPert ε`.
-/
theorem stationary_cex1bPert {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (isUnichain_cex1bPert hε).stationary =
      fun i : Fin 3 ↦ match i with | 0 => 2 / 3 - ε / 3 | 1 => 1 / 3 | 2 => ε / 3 := by
  rcases hε with ⟨h0, h1⟩
  symm
  refine (isUnichain_cex1bPert ⟨h0, h1⟩).eq_stationary ?_ ?_
  · refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> dsimp <;> linarith
    · rw [Fin.sum_univ_three]
      dsimp
      ring
  · ext j
    fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> ring

/-- **Counterexample 1b** (disproving literal Theorem 2.2 of `arXiv:2503.05137v2` even when all
closed communicating classes have equal cardinality `1`, due to transient states). -/
theorem erratum_thmMain_transientAsymmetry :
    IsStochasticMatrix cex1bP ∧
    ¬ cex1bP.IsIrreducible ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      IsStochasticMatrix (cex1bPert ε) ∧ (cex1bPert ε).IsIrreducible) ∧
    Tendsto
      (fun ε ↦ if h : ε ∈ Set.Ioo (0 : ℝ) 1 then (isUnichain_cex1bPert h).stationary 0 else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (2 / 3)) ∧
    Tendsto
      (fun ε ↦ if h : ε ∈ Set.Ioo (0 : ℝ) 1 then (isUnichain_cex1bPert h).stationary 1 else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 / 3)) ∧
    Tendsto
      (fun ε ↦ if h : ε ∈ Set.Ioo (0 : ℝ) 1 then (isUnichain_cex1bPert h).stationary 2 else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) ∧
    (2 / 3 : ℝ) ≠ 1 / 2 ∧
    (1 / 3 : ℝ) ≠ 1 / 2 := by
  refine ⟨isStochasticMatrix_cex1bP, not_isIrreducible_cex1bP,
    fun ε hε ↦ ⟨isStochasticMatrix_cex1bPert hε, isIrreducible_cex1bPert hε⟩,
    ?_, ?_, ?_, by norm_num, by norm_num⟩
  · have hcont : ContinuousAt (fun ε : ℝ ↦ 2 / 3 - ε / 3) 0 :=
      continuousAt_const.sub (continuousAt_id.div_const 3)
    have hlim := tendsto_nhdsWithin_Ioi_of_eq_on_Ioo
      (f := fun ε ↦ if h : ε ∈ Set.Ioo (0 : ℝ) 1 then (isUnichain_cex1bPert h).stationary 0 else 0)
      (g := fun ε : ℝ ↦ 2 / 3 - ε / 3) (fun ε hε ↦ by
        split_ifs
        rw [stationary_cex1bPert hε]) hcont
    simpa using hlim
  · refine tendsto_nhdsWithin_Ioi_of_eq_on_Ioo
      (f := fun ε ↦ if h : ε ∈ Set.Ioo (0 : ℝ) 1 then (isUnichain_cex1bPert h).stationary 1 else 0)
      (g := fun _ ↦ (1 / 3 : ℝ)) (fun ε hε ↦ ?_) continuousAt_const
    split_ifs
    rw [stationary_cex1bPert hε]
  · have hcont : ContinuousAt (fun ε : ℝ ↦ ε / 3) 0 := continuousAt_id.div_const 3
    have hlim := tendsto_nhdsWithin_Ioi_of_eq_on_Ioo
      (f := fun ε ↦ if h : ε ∈ Set.Ioo (0 : ℝ) 1 then (isUnichain_cex1bPert h).stationary 2 else 0)
      (g := fun ε : ℝ ↦ ε / 3) (fun ε hε ↦ by
        split_ifs
        rw [stationary_cex1bPert hε]) hcont
    simpa using hlim

end Counterexample1b

/-! ### Counterexample 2a: Unweighted Block-Average Matrix $\Gamma_Q$ (Theorem 2.3 & Prop. 4.1) -/

section Counterexample2a

/-- Uniform block-average matrix $\Gamma_Q$ associated to classes $C_0, \ldots, C_{m-1}$ and
perturbation matrix $Q$. -/
noncomputable def cexGamma {n m : ℕ} (C : Fin m → Finset (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ((C i).card : ℝ)⁻¹ * ∑ x ∈ C i, ∑ y ∈ C j, Q x y

@[simp]
private lemma cexGamma_apply {n m : ℕ} (C : Fin m → Finset (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin m) :
    cexGamma C Q i j = ((C i).card : ℝ)⁻¹ * ∑ x ∈ C i, ∑ y ∈ C j, Q x y := rfl

/-- Reducible $4 \times 4$ matrix with closed classes $C_0 = \{0, 1\}$ and $C_1 = \{2, 3\}$ of
equal cardinality $2$, each having internal stationary distribution $(2/3, 1/3)$. -/
noncomputable def cex2aP : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∨ i = 1 then (if j = 0 then 2 / 3 else if j = 1 then 1 / 3 else 0)
    else (if j = 2 then 2 / 3 else if j = 3 then 1 / 3 else 0)

@[simp]
private lemma cex2aP_apply (i j : Fin 4) :
    cex2aP i j =
      if i = 0 ∨ i = 1 then (if j = 0 then 2 / 3 else if j = 1 then 1 / 3 else 0)
      else (if j = 2 then 2 / 3 else if j = 3 then 1 / 3 else 0) := rfl

/-- Non-block-constant perturbation matrix $Q$ on `Fin 4`. -/
def cex2aQ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∨ i = 2 then (if j = 2 then 1 else 0) else (if j = 0 then 1 else 0)

@[simp]
private lemma cex2aQ_apply (i j : Fin 4) :
    cex2aQ i j =
      if i = 0 ∨ i = 2 then (if j = 2 then 1 else 0) else (if j = 0 then 1 else 0) := rfl

/-- The two closed communicating classes $C_0 = \{0, 1\}$ and $C_1 = \{2, 3\}$ of `cex2aP`. -/
def cex2aClasses : Fin 2 → Finset (Fin 4) :=
  fun k ↦ if k = 0 then {0, 1} else {2, 3}

theorem isStochasticMatrix_cex2aP : IsStochasticMatrix cex2aP := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_four]

theorem not_isIrreducible_cex2aP : ¬ cex2aP.IsIrreducible := by
  intro hIrr
  obtain ⟨m, hm, hpos⟩ := hIrr.hasAccess 0 2
  have hzero : ∀ k : ℕ, 1 ≤ k → ∀ i : Fin 4, i = 0 ∨ i = 1 →
      (cex2aP ^ k) i 2 = 0 ∧ (cex2aP ^ k) i 3 = 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      intro i hi
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · rcases hi with rfl | rfl <;> norm_num
      · obtain ⟨h02, h03⟩ := ih hk' 0 (Or.inl rfl)
        obtain ⟨h12, h13⟩ := ih hk' 1 (Or.inr rfl)
        rcases hi with rfl | rfl <;>
          simp [pow_succ', Matrix.mul_apply, Fin.sum_univ_four, h02, h03, h12, h13]
  linarith [(hzero m hm 0 (Or.inl rfl)).1]

theorem isStochasticMatrix_cex2aQ : IsStochasticMatrix cex2aQ := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_four]

/-- The unweighted block-average matrix $\Gamma_Q$ for `cex2aQ` has all entries equal to $1/2$.
-/
theorem cexGamma_cex2aQ_eq :
    cexGamma cex2aClasses cex2aQ = Matrix.of fun _ _ : Fin 2 ↦ (1 / 2 : ℝ) := by
  ext i j
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  fin_cases i <;> fin_cases j <;>
    simp [cexGamma_apply, cex2aClasses, sum_pair h01, sum_pair h23]

theorem isStochasticMatrix_cex2aGamma : IsStochasticMatrix (cexGamma cex2aClasses cex2aQ) := by
  rw [cexGamma_cex2aQ_eq]
  refine ⟨fun _ _ ↦ by norm_num, fun i ↦ ?_⟩
  fin_cases i <;> norm_num [Fin.sum_univ_two]

theorem isIrreducible_cex2aGamma : (cexGamma cex2aClasses cex2aQ).IsIrreducible := by
  rw [cexGamma_cex2aQ_eq]
  exact isIrreducible_of_pos_entries fun _ _ ↦ by norm_num

theorem isUnichain_cex2aGamma : (cexGamma cex2aClasses cex2aQ).IsUnichain :=
  isIrreducible_cex2aGamma.isUnichain isStochasticMatrix_cex2aGamma

theorem stationary_cex2aGamma :
    isUnichain_cex2aGamma.stationary = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
  symm
  refine isUnichain_cex2aGamma.eq_stationary ?_ ?_
  · exact ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩
  · ext j
    rw [cexGamma_cex2aQ_eq]
    fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Perturbed matrix $P_\varepsilon = (1 - \varepsilon) P + \varepsilon Q$ on `Fin 4`. -/
noncomputable def cex2aPert (ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 - ε) • cex2aP + ε • cex2aQ

@[simp]
private lemma cex2aPert_apply (ε : ℝ) (i j : Fin 4) :
    cex2aPert ε i j = (1 - ε) * cex2aP i j + ε * cex2aQ i j := by
  simp [cex2aPert]

theorem isStochasticMatrix_cex2aPert {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsStochasticMatrix (cex2aPert ε) := by
  rcases hε with ⟨h0, h1⟩
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · have hP : 0 ≤ cex2aP i j := isStochasticMatrix_cex2aP.nonneg i j
    have hQ : 0 ≤ cex2aQ i j := isStochasticMatrix_cex2aQ.nonneg i j
    simp only [cex2aPert_apply]
    nlinarith
  · simp only [cex2aPert_apply, Fin.sum_univ_four]
    fin_cases i <;> norm_num <;> linarith

private lemma mat_pow_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (k : ℕ) (i j : Fin n) : 0 ≤ (M ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun l _ ↦ mul_nonneg (ih i l) (hM l j)

private lemma pow_three_pos_of_witness {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (i k₁ k₂ j : Fin 4)
    (h1 : 0 < M i k₁) (h2 : 0 < M k₁ k₂) (h3 : 0 < M k₂ j) :
    0 < (M ^ 3) i j := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Matrix.mul_apply]
  refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (mat_pow_nonneg hM 2 i k) (hM k j))
    ⟨k₂, Finset.mem_univ k₂, mul_pos ?_ h3⟩
  rw [sq, Matrix.mul_apply]
  refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (hM i k) (hM k k₂))
    ⟨k₁, Finset.mem_univ k₁, mul_pos h1 h2⟩

/-- For every $\varepsilon \in (0, 1)$, `(cex2aPert ε ^ 3) i j > 0` for all $i, j$, hence
`cex2aPert ε` is irreducible (and unichain). -/
theorem isIrreducible_cex2aPert {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (cex2aPert ε).IsIrreducible := by
  have hst := isStochasticMatrix_cex2aPert hε
  rcases hε with ⟨h0, h1⟩
  rw [Matrix.isIrreducible_iff_exists_pow_pos hst.nonneg]
  intro i j
  refine ⟨3, by decide, ?_⟩
  have h00 : 0 < cex2aPert ε 0 0 := by simp; linarith
  have h01 : 0 < cex2aPert ε 0 1 := by simp; linarith
  have h02 : 0 < cex2aPert ε 0 2 := by simp; linarith
  have h10 : 0 < cex2aPert ε 1 0 := by simp; linarith
  have h22 : 0 < cex2aPert ε 2 2 := by simp; linarith
  have h23 : 0 < cex2aPert ε 2 3 := by simp; linarith
  have h30 : 0 < cex2aPert ε 3 0 := by simp; linarith
  have h32 : 0 < cex2aPert ε 3 2 := by simp; linarith
  fin_cases i <;> fin_cases j
  · exact pow_three_pos_of_witness hst.nonneg 0 0 0 0 h00 h00 h00
  · exact pow_three_pos_of_witness hst.nonneg 0 0 0 1 h00 h00 h01
  · exact pow_three_pos_of_witness hst.nonneg 0 0 0 2 h00 h00 h02
  · exact pow_three_pos_of_witness hst.nonneg 0 0 2 3 h00 h02 h23
  · exact pow_three_pos_of_witness hst.nonneg 1 0 0 0 h10 h00 h00
  · exact pow_three_pos_of_witness hst.nonneg 1 0 0 1 h10 h00 h01
  · exact pow_three_pos_of_witness hst.nonneg 1 0 0 2 h10 h00 h02
  · exact pow_three_pos_of_witness hst.nonneg 1 0 2 3 h10 h02 h23
  · exact pow_three_pos_of_witness hst.nonneg 2 3 0 0 h23 h30 h00
  · exact pow_three_pos_of_witness hst.nonneg 2 3 0 1 h23 h30 h01
  · exact pow_three_pos_of_witness hst.nonneg 2 2 2 2 h22 h22 h22
  · exact pow_three_pos_of_witness hst.nonneg 2 2 2 3 h22 h22 h23
  · exact pow_three_pos_of_witness hst.nonneg 3 0 0 0 h30 h00 h00
  · exact pow_three_pos_of_witness hst.nonneg 3 0 0 1 h30 h00 h01
  · exact pow_three_pos_of_witness hst.nonneg 3 0 0 2 h30 h00 h02
  · exact pow_three_pos_of_witness hst.nonneg 3 2 2 3 h32 h22 h23

theorem isUnichain_cex2aPert {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (cex2aPert ε).IsUnichain :=
  (isIrreducible_cex2aPert hε).isUnichain (isStochasticMatrix_cex2aPert hε)

/-- Exact stationary distribution of `cex2aPert ε` for $\varepsilon \in (0, 1)$. -/
theorem stationary_cex2aPert {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (isUnichain_cex2aPert hε).stationary =
      fun i : Fin 4 ↦ match i with
        | 0 => (2 + ε) * (1 - ε) / 9
        | 1 => (1 - ε) ^ 2 / 9
        | 2 => (2 + ε) ^ 2 / 9
        | 3 => (2 + ε) * (1 - ε) / 9 := by
  rcases hε with ⟨h0, h1⟩
  symm
  refine (isUnichain_cex2aPert ⟨h0, h1⟩).eq_stationary ?_ ?_
  · refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> dsimp <;> positivity
    · rw [Fin.sum_univ_four]
      dsimp
      ring
  · ext j
    fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four] <;> ring

/-- **Counterexample 2a** (disproving literal Theorem 2.3, Proposition 4.1, and Remark 2.4(3) of
`arXiv:2503.05137v2` when $Q$ is not block-constant). -/
theorem erratum_thmGeneral_unweightedGamma :
    IsStochasticMatrix cex2aP ∧
    ¬ cex2aP.IsIrreducible ∧
    IsStochasticMatrix cex2aQ ∧
    (cexGamma cex2aClasses cex2aQ).IsIrreducible ∧
    isUnichain_cex2aGamma.stationary 0 = 1 / 2 ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      IsStochasticMatrix (cex2aPert ε) ∧ (cex2aPert ε).IsIrreducible) ∧
    Tendsto
      (fun ε ↦ if h : ε ∈ Set.Ioo (0 : ℝ) 1 then (isUnichain_cex2aPert h).stationary 0 else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (2 / 9)) ∧
    Tendsto
      (fun ε ↦ if h : ε ∈ Set.Ioo (0 : ℝ) 1 then
        (isUnichain_cex2aPert h).stationary 0 + (isUnichain_cex2aPert h).stationary 1 else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 / 3)) ∧
    (2 / 9 : ℝ) ≠ (2 / 3) * (1 / 2) ∧
    (1 / 3 : ℝ) ≠ 1 / 2 := by
  refine ⟨isStochasticMatrix_cex2aP, not_isIrreducible_cex2aP, isStochasticMatrix_cex2aQ,
    isIrreducible_cex2aGamma, by rw [stationary_cex2aGamma],
    fun ε hε ↦ ⟨isStochasticMatrix_cex2aPert hε, isIrreducible_cex2aPert hε⟩,
    ?_, ?_, by norm_num, by norm_num⟩
  · have hcont : ContinuousAt (fun ε : ℝ ↦ (2 + ε) * (1 - ε) / 9) 0 :=
      ((continuousAt_const.add continuousAt_id).mul
        (continuousAt_const.sub continuousAt_id)).div_const 9
    have hlim := tendsto_nhdsWithin_Ioi_of_eq_on_Ioo
      (f := fun ε ↦ if h : ε ∈ Set.Ioo (0 : ℝ) 1 then (isUnichain_cex2aPert h).stationary 0 else 0)
      (g := fun ε : ℝ ↦ (2 + ε) * (1 - ε) / 9) (fun ε hε ↦ by
        split_ifs
        rw [stationary_cex2aPert hε]) hcont
    simpa using hlim
  · have hcont : ContinuousAt (fun ε : ℝ ↦ (2 + ε) * (1 - ε) / 9 + (1 - ε) ^ 2 / 9) 0 :=
      (((continuousAt_const.add continuousAt_id).mul
        (continuousAt_const.sub continuousAt_id)).div_const 9).add
        (((continuousAt_const.sub continuousAt_id).pow 2).div_const 9)
    have hlim := tendsto_nhdsWithin_Ioi_of_eq_on_Ioo
      (f := fun ε ↦ if h : ε ∈ Set.Ioo (0 : ℝ) 1 then
        (isUnichain_cex2aPert h).stationary 0 + (isUnichain_cex2aPert h).stationary 1 else 0)
      (g := fun ε : ℝ ↦ (2 + ε) * (1 - ε) / 9 + (1 - ε) ^ 2 / 9) (fun ε hε ↦ by
        split_ifs
        rw [stationary_cex2aPert hε]) hcont
    have hval : ((2 + (0 : ℝ)) * (1 - 0) / 9 + (1 - 0) ^ 2 / 9 : ℝ) = 1 / 3 := by norm_num
    rwa [hval] at hlim

end Counterexample2a

/-! ### Counterexample 2b: Transient States Break Remark 2.4(1) and Stochasticity of $\Gamma_Q$ -/

section Counterexample2b

/-- Closed communicating classes $\{0\}$ and $\{1\}$ of `cex1bP`. -/
def cex1bClasses : Fin 2 → Finset (Fin 3) :=
  fun k ↦ if k = 0 then {0} else {1}

/-- Perturbation $Q_1$ on `Fin 3` whose restricted block-average $\Gamma_{Q_1}$ is the
irreducible $2 \times 2$ swap matrix, while $(1 - \varepsilon) P + \varepsilon Q_1$ is reducible
for all $\varepsilon \in (0, 1)$. -/
def cex2bQ1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 1 then 1 else 0) else (if j = 0 then 1 else 0)

@[simp]
private lemma cex2bQ1_apply (i j : Fin 3) :
    cex2bQ1 i j = if i = 0 then (if j = 1 then 1 else 0) else (if j = 0 then 1 else 0) := rfl

/-- Perturbation $Q_2$ on `Fin 3` that is row-stochastic, yet its block-average $\Gamma_{Q_2}$
fails to be row-stochastic because row $0$ of $Q_2$ jumps into transient state `2`. -/
def cex2bQ2 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 2 then 1 else 0) else (if j = 0 then 1 else 0)

@[simp]
private lemma cex2bQ2_apply (i j : Fin 3) :
    cex2bQ2 i j = if i = 0 then (if j = 2 then 1 else 0) else (if j = 0 then 1 else 0) := rfl

theorem isStochasticMatrix_cex2bQ1 : IsStochasticMatrix cex2bQ1 := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_three]

theorem isIrreducible_cexGamma_cex2bQ1 : (cexGamma cex1bClasses cex2bQ1).IsIrreducible := by
  have hnn : ∀ i j : Fin 2, 0 ≤ cexGamma cex1bClasses cex2bQ1 i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [cexGamma_apply, cex1bClasses]
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  intro i j
  fin_cases i <;> fin_cases j
  · refine ⟨2, by decide, ?_⟩
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
    simp [cexGamma_apply, cex1bClasses]
  · refine ⟨1, by decide, ?_⟩
    simp [cexGamma_apply, cex1bClasses]
  · refine ⟨1, by decide, ?_⟩
    simp [cexGamma_apply, cex1bClasses]
  · refine ⟨2, by decide, ?_⟩
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
    simp [cexGamma_apply, cex1bClasses]

theorem not_isIrreducible_cex2bPert1 (ε : ℝ) :
    ¬ ((1 - ε) • cex1bP + ε • cex2bQ1).IsIrreducible := by
  refine not_isIrreducible_of_zero_col 0 2 fun i ↦ ?_
  fin_cases i <;> simp

theorem isStochasticMatrix_cex2bQ2 : IsStochasticMatrix cex2bQ2 := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_three]

theorem not_isStochasticMatrix_cexGamma_cex2bQ2 :
    ¬ IsStochasticMatrix (cexGamma cex1bClasses cex2bQ2) := by
  intro hst
  have hrow := hst.row_sum 0
  rw [Fin.sum_univ_two] at hrow
  simp [cexGamma_apply, cex1bClasses] at hrow

/-- **Counterexample 2b** (disproving Remark 2.4(1) and row-stochasticity of $\Gamma_Q$ in the
presence of transient states). -/
theorem erratum_remark_irreducible_and_stochastic_transient :
    IsStochasticMatrix cex2bQ1 ∧
    (cexGamma cex1bClasses cex2bQ1).IsIrreducible ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ¬ ((1 - ε) • cex1bP + ε • cex2bQ1).IsIrreducible) ∧
    IsStochasticMatrix cex2bQ2 ∧
    cexGamma cex1bClasses cex2bQ2 0 0 + cexGamma cex1bClasses cex2bQ2 0 1 = 0 ∧
    ¬ IsStochasticMatrix (cexGamma cex1bClasses cex2bQ2) := by
  refine ⟨isStochasticMatrix_cex2bQ1, isIrreducible_cexGamma_cex2bQ1,
    fun ε _ ↦ not_isIrreducible_cex2bPert1 ε, isStochasticMatrix_cex2bQ2, ?_,
    not_isStochasticMatrix_cexGamma_cex2bQ2⟩
  simp [cexGamma_apply, cex1bClasses]

end Counterexample2b

/-! ### Counterexample 2c: Section 4 Skeleton-Product Identity Failure -/

section Counterexample2c

/-- Partition of `Fin 4` into three classes $C_0 = \{0, 1\}$, $C_1 = \{2\}$, $C_2 = \{3\}$. -/
def cex2cClasses : Fin 3 → Finset (Fin 4) :=
  fun k ↦ match k with
    | 0 => {0, 1}
    | 1 => {2}
    | 2 => {3}

/-- Star in-arborescence on `Fin 3` rooted at `0` ($1 \to 0$ and $2 \to 0$). -/
def cex2cStar : Fin 3 → Fin 3 := fun _ ↦ 0

theorem isInArborescence_cex2cStar : Matrix.IsInArborescence (0 : Fin 3) cex2cStar :=
  ⟨rfl, fun _ ↦ ⟨1, rfl⟩⟩

/-- Stochastic matrix $Q$ on `Fin 4` with $Q(2, 0) = 1$ and $Q(3, 1) = 1$. -/
def cex2cQ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 3 then (if j = 1 then 1 else 0) else (if j = 0 then 1 else 0)

@[simp]
private lemma cex2cQ_apply (i j : Fin 4) :
    cex2cQ i j = if i = 3 then (if j = 1 then 1 else 0) else (if j = 0 then 1 else 0) := rfl

theorem isStochasticMatrix_cex2cQ : IsStochasticMatrix cex2cQ := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_four]

/-- Out-star stochastic matrix $Q_{\mathrm{out}}$ on `Fin 4` with $Q_{\mathrm{out}}(0, 2) = 1$ and
$Q_{\mathrm{out}}(1, 3) = 1$. -/
def cex2cQOut : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 2 then 1 else 0)
    else if i = 1 then (if j = 3 then 1 else 0)
    else (if j = 0 then 1 else 0)

@[simp]
private lemma cex2cQOut_apply (i j : Fin 4) :
    cex2cQOut i j =
      if i = 0 then (if j = 2 then 1 else 0)
      else if i = 1 then (if j = 3 then 1 else 0)
      else (if j = 0 then 1 else 0) := rfl

theorem isStochasticMatrix_cex2cQOut : IsStochasticMatrix cex2cQOut := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_four]

/-- **Counterexample 2c** (disproving the Section 4 skeleton-product identity
$|h|_\Gamma = \sum (\prod |C_k|)^{-1} \prod_{(u,v)\in h} Q(x_u, x_v)$). -/
theorem erratum_sec5_skeletonProduct_identity :
    IsStochasticMatrix cex2cQ ∧
    Matrix.IsInArborescence (0 : Fin 3) cex2cStar ∧
    cexGamma cex2cClasses cex2cQ 1 0 * cexGamma cex2cClasses cex2cQ 2 0 = 1 ∧
    (2 * 1 * 1 : ℝ)⁻¹ * ∑ x₀ ∈ ({0, 1} : Finset (Fin 4)), cex2cQ 2 x₀ * cex2cQ 3 x₀ = 0 ∧
    cexGamma cex2cClasses cex2cQ 1 0 * cexGamma cex2cClasses cex2cQ 2 0 ≠
      (2 * 1 * 1 : ℝ)⁻¹ * ∑ x₀ ∈ ({0, 1} : Finset (Fin 4)), cex2cQ 2 x₀ * cex2cQ 3 x₀ ∧
    IsStochasticMatrix cex2cQOut ∧
    cexGamma cex2cClasses cex2cQOut 0 1 * cexGamma cex2cClasses cex2cQOut 0 2 = 1 / 4 ∧
    (2 * 1 * 1 : ℝ)⁻¹ * ∑ x₀ ∈ ({0, 1} : Finset (Fin 4)),
      cex2cQOut x₀ 2 * cex2cQOut x₀ 3 = 0 := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  refine ⟨isStochasticMatrix_cex2cQ, isInArborescence_cex2cStar, ?_, ?_, ?_,
    isStochasticMatrix_cex2cQOut, ?_, ?_⟩
  · simp [cexGamma_apply, cex2cClasses, sum_pair h01]
  · simp [sum_pair h01]
  · simp [cexGamma_apply, cex2cClasses, sum_pair h01]
  · simp [cexGamma_apply, cex2cClasses, sum_pair h01]
    norm_num
  · simp [sum_pair h01]

end Counterexample2c

/-! ### Counterexample 3: Unadjusted Leaf-Product Formula in Bradley--Terry Walk (Example 5.2) -/

section Counterexample3

/-- Node popularity weights $w = (2, 1, 1)$ on `Fin 3`. -/
def cex3Weight : Fin 3 → ℝ :=
  fun i ↦ if i = 0 then 2 else 1

@[simp]
private lemma cex3Weight_apply (i : Fin 3) :
    cex3Weight i = if i = 0 then 2 else 1 := rfl

/-- Total out-neighbor weight $W(i) = \sum_{k \neq i} w(k)$ on the complete loopless digraph on
`Fin 3`. -/
def cex3TotalWeight (i : Fin 3) : ℝ :=
  ∑ k ∈ univ.filter (fun k : Fin 3 ↦ i ≠ k), cex3Weight k

private lemma cex3TotalWeight_eq (i : Fin 3) :
    cex3TotalWeight i = if i = 0 then 2 else 3 := by
  fin_cases i
  · have hf : univ.filter (fun k : Fin 3 ↦ (0 : Fin 3) ≠ k) = {1, 2} := by decide
    simp [cex3TotalWeight, hf, sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    norm_num
  · have hf : univ.filter (fun k : Fin 3 ↦ (1 : Fin 3) ≠ k) = {0, 2} := by decide
    simp [cex3TotalWeight, hf, sum_pair (by decide : (0 : Fin 3) ≠ 2)]
    norm_num
  · have hf : univ.filter (fun k : Fin 3 ↦ (2 : Fin 3) ≠ k) = {0, 1} := by decide
    simp [cex3TotalWeight, hf, sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    norm_num

/-- Node-weighted Bradley--Terry transition matrix $P(i, j) = w(j) / W(i)$ ($i \neq j$) on
`Fin 3`. -/
noncomputable def cex3P : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j then cex3Weight j / cex3TotalWeight i else 0

@[simp]
private lemma cex3P_apply (i j : Fin 3) :
    cex3P i j = if i ≠ j then cex3Weight j / cex3TotalWeight i else 0 := rfl

theorem isStochasticMatrix_cex3P : IsStochasticMatrix cex3P := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [cex3TotalWeight_eq] <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_three, cex3TotalWeight_eq] <;> norm_num

theorem isIrreducible_cex3P : cex3P.IsIrreducible := by
  have hst := isStochasticMatrix_cex3P
  rw [Matrix.isIrreducible_iff_exists_pow_pos hst.nonneg]
  intro i j
  by_cases hij : i = j
  · subst hij
    refine ⟨2, by decide, ?_⟩
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> simp [cex3TotalWeight_eq] <;> norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [pow_one]
    fin_cases i <;> fin_cases j <;> simp_all [cex3TotalWeight_eq]

theorem isUnichain_cex3P : cex3P.IsUnichain :=
  isIrreducible_cex3P.isUnichain isStochasticMatrix_cex3P

/-- Unique stationary distribution $\pi = (2/5, 3/10, 3/10)$ of `cex3P`. -/
theorem stationary_cex3P :
    isUnichain_cex3P.stationary = fun i : Fin 3 ↦ if i = 0 then 2 / 5 else 3 / 10 := by
  symm
  refine isUnichain_cex3P.eq_stationary ?_ ?_
  · refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> dsimp <;> norm_num
    · norm_num [Fin.sum_univ_three]
  · ext j
    fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, cex3TotalWeight_eq] <;>
      norm_num

/-- Set of leaves of a functional graph $f : \mathrm{Fin}\,3 \to \mathrm{Fin}\,3$ (vertices with
no incoming edge under $f$). -/
def cex3Leaves (f : Fin 3 → Fin 3) : Finset (Fin 3) :=
  univ.filter (fun v ↦ ∀ u : Fin 3, f u ≠ v)

/-- Unadjusted leaf-product sum $\sum_{A \in H_i} \frac{W(i)}{\prod_{j \in L(A)} w(j)}$ from
Example 5.2 of `arXiv:2503.05137v2`. -/
noncomputable def cex3UnadjustedSum (i : Fin 3) : ℝ := by
  classical
  exact ∑ f : {f : Fin 3 → Fin 3 // Matrix.IsInArborescence i f},
    cex3TotalWeight i / ∏ j ∈ cex3Leaves f.1, cex3Weight j

/-- For every root $i \in \mathrm{Fin}\,3$, the unadjusted leaf-product sum equals $6$. -/
theorem cex3UnadjustedSum_eq_six (i : Fin 3) : cex3UnadjustedSum i = 6 := by
  classical
  rw [cex3UnadjustedSum]
  have hsum :
      (∑ f : {f : Fin 3 → Fin 3 // Matrix.IsInArborescence i f},
        cex3TotalWeight i / ∏ j ∈ cex3Leaves f.1, cex3Weight j) =
      ∑ k : Fin 3, cex3TotalWeight i / ∏ j ∈ cex3Leaves (fin3ArbFun i k), cex3Weight j :=
    Fintype.sum_equiv (fin3ArbEquiv i)
      (fun f ↦ cex3TotalWeight i / ∏ j ∈ cex3Leaves f.1, cex3Weight j)
      (fun k ↦ cex3TotalWeight i / ∏ j ∈ cex3Leaves (fin3ArbFun i k), cex3Weight j)
      fun ⟨f, hf⟩ ↦ by
        congr 3
        exact congrArg Subtype.val ((fin3ArbEquiv i).left_inv ⟨f, hf⟩).symm
  rw [hsum, Fin.sum_univ_three]
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · have h0 : cex3Leaves (fin3ArbFun 0 0) = {1, 2} := by decide
    have h1 : cex3Leaves (fin3ArbFun 0 1) = {2} := by decide
    have h2 : cex3Leaves (fin3ArbFun 0 2) = {1} := by decide
    rw [h0, h1, h2, prod_pair (by decide : (1 : Fin 3) ≠ 2), prod_singleton, prod_singleton]
    simp [cex3TotalWeight_eq]
    norm_num
  · have h0 : cex3Leaves (fin3ArbFun 1 0) = {0, 2} := by decide
    have h1 : cex3Leaves (fin3ArbFun 1 1) = {2} := by decide
    have h2 : cex3Leaves (fin3ArbFun 1 2) = {0} := by decide
    rw [h0, h1, h2, prod_pair (by decide : (0 : Fin 3) ≠ 2), prod_singleton, prod_singleton]
    simp [cex3TotalWeight_eq]
    norm_num
  · have h0 : cex3Leaves (fin3ArbFun 2 0) = {0, 1} := by decide
    have h1 : cex3Leaves (fin3ArbFun 2 1) = {1} := by decide
    have h2 : cex3Leaves (fin3ArbFun 2 2) = {0} := by decide
    rw [h0, h1, h2, prod_pair (by decide : (0 : Fin 3) ≠ 1), prod_singleton, prod_singleton]
    simp [cex3TotalWeight_eq]
    norm_num

/-- On `Fin 3`, for any rooted in-arborescence `f` rooted at `i`, `cex3Leaves f` coincides with
the set of vertices having no incoming non-root edge. -/
theorem cex3Leaves_eq_nonroot {i : Fin 3} {f : Fin 3 → Fin 3} (hf : Matrix.IsInArborescence i f) :
    cex3Leaves f = univ.filter (fun v ↦ ∀ u : Fin 3, u ≠ i → f u ≠ v) := by
  have htab : ∀ r k : Fin 3, cex3Leaves (fin3ArbFun r k) =
      univ.filter (fun v ↦ ∀ u : Fin 3, u ≠ r → fin3ArbFun r k u ≠ v) := by
    intro r k
    fin_cases r <;> fin_cases k <;> decide
  have hfeq : f = fin3ArbFun i ((fin3ArbEquiv i) ⟨f, hf⟩) :=
    congrArg Subtype.val ((fin3ArbEquiv i).left_inv ⟨f, hf⟩).symm
  rw [hfeq]
  exact htab i _

/-- **Counterexample 3** (disproving Example 5.2's unadjusted leaf-product proportionality formula
for node-weighted Bradley--Terry random walks in `arXiv:2503.05137v2`). -/
theorem erratum_example2_bradleyTerry_star :
    IsStochasticMatrix cex3P ∧
    cex3P.IsIrreducible ∧
    isUnichain_cex3P.stationary 0 = 2 / 5 ∧
    (∀ i : Fin 3, cex3UnadjustedSum i = 6) ∧
    cex3UnadjustedSum 0 / (∑ j : Fin 3, cex3UnadjustedSum j) = 1 / 3 ∧
    (1 / 3 : ℝ) ≠ 2 / 5 := by
  refine ⟨isStochasticMatrix_cex3P, isIrreducible_cex3P, ?_, cex3UnadjustedSum_eq_six, ?_,
    by norm_num⟩
  · rw [stationary_cex3P]
    norm_num
  · simp_rw [cex3UnadjustedSum_eq_six]
    norm_num [Fin.sum_univ_three]

end Counterexample3

attribute [nolint defsWithUnderscore] cex1aP cex1aPert cex1bP cex1bPert cexGamma cex2aP cex2aQ
  cex2aClasses cex2aPert cex1bClasses cex2bQ1 cex2bQ2 cex2cClasses cex2cStar cex2cQ cex2cQOut
  cex3Weight cex3TotalWeight cex3P cex3Leaves cex3UnadjustedSum

end Papers.arxiv_2503_05137
