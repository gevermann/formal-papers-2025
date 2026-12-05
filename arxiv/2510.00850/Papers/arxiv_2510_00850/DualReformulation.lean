module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Khalid, Bradley Sturt, "Assortment
   Optimization and the Sample Average Approximation", arXiv:2510.00850 (v1),
   https://arxiv.org/abs/2510.00850v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00850.BendersPreliminaries

/-!
# Chain-Constrained Dual Reformulation and Equivalence

This module formalizes Section 4.1 and Appendix C of Hassaan Khalid and Bradley Sturt, *Assortment
Optimization and the Sample Average Approximation* (`arXiv:2510.00850v1`), under standard Lean
axioms:

1. **Pareto cuts in `DualCutFeasible`**: dominance relation `DominatesDualCut`, Pareto cut
   predicate `IsParetoDualCut`, irreflexivity and transitivity, and equivalence of dominance over
   `RelaxedAssortment` vs `BinaryAssortment` (Footnote 4).
2. **Chain-constrained dual reformulation**: considered revenues `consideredRevenues` and maximum
   considered revenue `maxConsideredRev` (with `2 ≤ card` and `0 < maxConsideredRev` when
   `1 ≤ numPreferred σk`), chain-constrained feasible set `ChainDualFeasible`, reformulated
   objective `chainDualObj`, chain dominance `DominatesChainCut`, and Pareto chain cuts
   `IsParetoChainCut` (including Footnote 5 binary equivalence).
3. **Exact equivalence of `(prob:dual)` and `(prob:dual_reform)`**: constructive mappings
   `dualCutOfChain` and `chainOfDualCut`, feasibility and objective-preservation theorems
   (`thm:reform_easy` and `thm:reform_hard`), optimality predicates `IsOptimalDualCut` and
   `IsOptimalChainCut`, optimal-value equality `sInf (chainDualObj '' ChainDualFeasible) =
   innerValue`, and Pareto preservation (`thm:reform`).

## Main declarations

* `Papers.arxiv_2510_00850.DominatesDualCut`, `Papers.arxiv_2510_00850.IsParetoDualCut`,
  `Papers.arxiv_2510_00850.dominatesDualCut_iff_binaryAssortment`.
* `Papers.arxiv_2510_00850.consideredRevenues`, `Papers.arxiv_2510_00850.maxConsideredRev`,
  `Papers.arxiv_2510_00850.ChainDualFeasible`, `Papers.arxiv_2510_00850.chainDualObj`,
  `Papers.arxiv_2510_00850.DominatesChainCut`, `Papers.arxiv_2510_00850.IsParetoChainCut`,
  `Papers.arxiv_2510_00850.dominatesChainCut_iff_binaryAssortment`.
* `Papers.arxiv_2510_00850.maxAllRev`, `Papers.arxiv_2510_00850.dualCutOfChain`,
  `Papers.arxiv_2510_00850.chainOfDualCut`, `Papers.arxiv_2510_00850.thm_reform_easy`,
  `Papers.arxiv_2510_00850.thm_reform_hard`, `Papers.arxiv_2510_00850.IsOptimalDualCut`,
  `Papers.arxiv_2510_00850.IsOptimalChainCut`, `Papers.arxiv_2510_00850.thm_reform`,
  `Papers.arxiv_2510_00850.sInf_chainDualObj_eq_innerValue`.

## Source correspondence

* `\label{defn:pareto}` (Footnote 4): `DominatesDualCut`, `IsParetoDualCut`,
  `dominatesDualCut_iff_binaryAssortment`.
* `\label{sec:main_alg:reform}`, `\label{defn:pareto_reform}`
  (Footnote 5): `consideredRevenues`, `maxConsideredRev`, `ChainDualFeasible`, `chainDualObj`,
  `DominatesChainCut`, `IsParetoChainCut`, `dominatesChainCut_iff_binaryAssortment`.
* `\label{thm:reform}`,
  `\label{prop:reform_hard:obj}`: `maxAllRev`, `dualCutOfChain`, `chainOfDualCut`,
  `dualCutOfChain_mem_dualCutFeasible`, `chainDualObj_eq_dualCutObj_dualCutOfChain`,
  `thm_reform_easy`, `chainOfDualCut_mem_chainDualFeasible`, `claim_back_from_travel_1`,
  `claim_back_from_travel_2`, `chainDualObj_chainOfDualCut_le_dualCutObj`, `thm_reform_hard`,
  `IsOptimalDualCut`, `IsOptimalChainCut`, `thm_reform`, `sInf_chainDualObj_eq_innerValue`.

## Formalization Notes

None.
-/
@[expose] public section

namespace Papers.arxiv_2510_00850

open Finset

private lemma sum_Ico_sub_telescope (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ m ∈ Ico a b, (f (m + 1) - f m) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [← insert_Ico_right_eq_Ico_add_one hk, sum_insert right_notMem_Ico, ih]
    ring

/-! ### 1. Pareto Cuts in DualCutFeasible -/

/-- Dual cut `c` dominates dual cut `c'` if `dualCutObj σk c x ≤ dualCutObj σk c' x` for all
`x ∈ RelaxedAssortment N`, with strict inequality at some `xBar ∈ RelaxedAssortment N`. -/
def DominatesDualCut {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) (c c' : DualCut N) : Prop :=
  (∀ x ∈ RelaxedAssortment N, dualCutObj σk c x ≤ dualCutObj σk c' x) ∧
    ∃ xBar ∈ RelaxedAssortment N, dualCutObj σk c xBar < dualCutObj σk c' xBar

lemma dominatesDualCut_def {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) (c c' : DualCut N) :
    DominatesDualCut σk c c' =
      ((∀ x ∈ RelaxedAssortment N, dualCutObj σk c x ≤ dualCutObj σk c' x) ∧
        ∃ xBar ∈ RelaxedAssortment N, dualCutObj σk c xBar < dualCutObj σk c' xBar) := rfl

@[simp, grind =]
lemma dominatesDualCut_iff {N : ℕ} {σk : Equiv.Perm (Fin (N + 1))} {c c' : DualCut N} :
    DominatesDualCut σk c c' ↔
      (∀ x ∈ RelaxedAssortment N, dualCutObj σk c x ≤ dualCutObj σk c' x) ∧
        ∃ xBar ∈ RelaxedAssortment N, dualCutObj σk c xBar < dualCutObj σk c' xBar := .rfl

/-- `c ∈ DualCutFeasible r σk` is a Pareto cut if no `c' ∈ DualCutFeasible r σk` dominates it. -/
def IsParetoDualCut {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (c : DualCut N) : Prop :=
  c ∈ DualCutFeasible r σk ∧ ¬ ∃ c' ∈ DualCutFeasible r σk, DominatesDualCut σk c' c

lemma isParetoDualCut_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (c : DualCut N) :
    IsParetoDualCut r σk c =
      (c ∈ DualCutFeasible r σk ∧ ¬ ∃ c' ∈ DualCutFeasible r σk, DominatesDualCut σk c' c) :=
  rfl

@[simp, grind =]
lemma isParetoDualCut_iff {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    {c : DualCut N} :
    IsParetoDualCut r σk c ↔
      c ∈ DualCutFeasible r σk ∧ ¬ ∃ c' ∈ DualCutFeasible r σk, DominatesDualCut σk c' c :=
  .rfl

/-- No dual cut dominates itself. -/
theorem DominatesDualCut.irrefl {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) (c : DualCut N) :
    ¬ DominatesDualCut σk c c := by
  rintro ⟨_, _, _, hlt⟩
  exact lt_irrefl _ hlt

/-- Dominance on dual cuts is transitive. -/
theorem DominatesDualCut.trans {N : ℕ} {σk : Equiv.Perm (Fin (N + 1))} {c₁ c₂ c₃ : DualCut N}
    (h₁₂ : DominatesDualCut σk c₁ c₂) (h₂₃ : DominatesDualCut σk c₂ c₃) :
    DominatesDualCut σk c₁ c₃ := by
  refine ⟨fun x hx ↦ (h₁₂.1 x hx).trans (h₂₃.1 x hx), ?_⟩
  rcases h₁₂.2 with ⟨x₁, hx₁, hlt₁⟩
  exact ⟨x₁, hx₁, hlt₁.trans_le (h₂₃.1 x₁ hx₁)⟩

private lemma affineMap_dualCutObj_le_of_binary {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    (c c' : DualCut N) (hbin : ∀ x ∈ BinaryAssortment N, dualCutObj σk c x ≤ dualCutObj σk c' x) :
    ∀ x ∈ RelaxedAssortment N, dualCutObj σk c x ≤ dualCutObj σk c' x := by
  let S : Set (Fin (N + 1) → ℝ) := {x | dualCutObj σk c x ≤ dualCutObj σk c' x}
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have hx' : dualCutObj σk c x ≤ dualCutObj σk c' x := hx
    have hy' : dualCutObj σk c y ≤ dualCutObj σk c' y := hy
    have hlin : ∀ d : DualCut N,
        dualCutObj σk d (a • x + b • y) =
          a * dualCutObj σk d x + b * dualCutObj σk d y := fun d ↦ by
      simp only [dualCutObj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ha1 : a * d.gamma + b * d.gamma = d.gamma := by
        calc a * d.gamma + b * d.gamma = (a + b) * d.gamma := by ring
          _ = d.gamma := by rw [hab, one_mul]
      have hsum :
          ∑ ℓ : Fin (N + 1),
              (d.alpha ℓ - d.beta ℓ) * (a * x (sortedProduct σk ℓ) + b * y (sortedProduct σk ℓ)) =
            a * ∑ ℓ : Fin (N + 1), (d.alpha ℓ - d.beta ℓ) * x (sortedProduct σk ℓ) +
              b * ∑ ℓ : Fin (N + 1), (d.alpha ℓ - d.beta ℓ) * y (sortedProduct σk ℓ) := by
        simp only [mul_sum]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun ℓ _ ↦ by ring
      rw [hsum]
      linarith
    change dualCutObj σk c (a • x + b • y) ≤ dualCutObj σk c' (a • x + b • y)
    rw [hlin c, hlin c']
    exact add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
  have hsub : convexHull ℝ (BinaryAssortment N) ⊆ S := convexHull_min hbin hconv
  rw [convexHull_binaryAssortment] at hsub
  exact fun x hx ↦ hsub hx

/-- Dual cut dominance over `RelaxedAssortment N` is equivalent to dominance over
`BinaryAssortment N`. -/
theorem dominatesDualCut_iff_binaryAssortment {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    (c c' : DualCut N) :
    DominatesDualCut σk c c' ↔
      (∀ x ∈ BinaryAssortment N, dualCutObj σk c x ≤ dualCutObj σk c' x) ∧
        ∃ xBar ∈ BinaryAssortment N, dualCutObj σk c xBar < dualCutObj σk c' xBar := by
  constructor
  · rintro ⟨hle, xBar, hxBar, hlt⟩
    refine ⟨fun x hx ↦ hle x (binaryAssortment_subset_relaxedAssortment N hx), ?_⟩
    by_contra! hge
    have hge' := affineMap_dualCutObj_le_of_binary σk c' c hge xBar hxBar
    exact not_lt_of_ge hge' hlt
  · rintro ⟨hbin, xBar, hxBar, hlt⟩
    exact ⟨affineMap_dualCutObj_le_of_binary σk c c' hbin,
      ⟨xBar, binaryAssortment_subset_relaxedAssortment N hxBar, hlt⟩⟩

/-! ### 2. Chain-Constrained Dual Reformulation -/

/-- Set of unique product revenues among products not less preferred than the no-purchase option
under ranking `σk` ($\mathcal{R}_k$). -/
noncomputable def consideredRevenues {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1))) :
    Finset ℝ := by
  classical
  exact univ.image (fun ℓ : Fin (numPreferred σk + 1) ↦ r (prefProduct σk ℓ))

lemma consideredRevenues_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1))) :
    consideredRevenues r σk =
      @Finset.image _ _ (Classical.decEq ℝ)
        (fun ℓ : Fin (numPreferred σk + 1) ↦ r (prefProduct σk ℓ)) univ := by
  classical
  rfl


@[simp, grind =]
lemma mem_consideredRevenues_iff {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    {v : ℝ} :
    v ∈ consideredRevenues r σk ↔
      ∃ ℓ : Fin (numPreferred σk + 1), r (prefProduct σk ℓ) = v := by
  classical
  simp [consideredRevenues]

/-- Maximum considered revenue $\bar{r}_k = \max \mathcal{R}_k$. -/
noncomputable def maxConsideredRev {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) : ℝ :=
  (consideredRevenues r σk).max' (by
    classical
    simp [consideredRevenues])

lemma maxConsideredRev_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1))) :
    maxConsideredRev r σk = (consideredRevenues r σk).max' (by
      classical
      simp [consideredRevenues]) := rfl

/-- Zero belongs to `consideredRevenues r σk` under `IsAssortmentRevenue r`. -/
theorem zero_mem_consideredRevenues {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    (σk : Equiv.Perm (Fin (N + 1))) :
    0 ∈ consideredRevenues r σk := by
  rw [mem_consideredRevenues_iff]
  exact ⟨Fin.last (numPreferred σk), by rw [prefProduct_last, hr.last_eq_zero]⟩

/-- Every considered product revenue `r (prefProduct σk ℓ)` is bounded above by
`maxConsideredRev r σk`. -/
theorem le_maxConsideredRev {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (ℓ : Fin (numPreferred σk + 1)) :
    r (prefProduct σk ℓ) ≤ maxConsideredRev r σk :=
  le_max' _ _ (mem_consideredRevenues_iff.mpr ⟨ℓ, rfl⟩)

/-- There exists a prefix index `ℓ : Fin (numPreferred σk + 1)` attaining `maxConsideredRev r σk`.
-/
theorem exists_prefProduct_eq_maxConsideredRev {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) :
    ∃ ℓ : Fin (numPreferred σk + 1), r (prefProduct σk ℓ) = maxConsideredRev r σk :=
  mem_consideredRevenues_iff.mp (max'_mem _ _)

/-- Under `IsAssortmentRevenue r`, `0 ≤ maxConsideredRev r σk`. -/
theorem maxConsideredRev_nonneg {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    (σk : Equiv.Perm (Fin (N + 1))) :
    0 ≤ maxConsideredRev r σk := by
  calc (0 : ℝ) = r (prefProduct σk (Fin.last (numPreferred σk))) := by
        rw [prefProduct_last, hr.last_eq_zero]
    _ ≤ maxConsideredRev r σk := le_maxConsideredRev r σk _

/-- Under `IsAssortmentRevenue r` and `1 ≤ numPreferred σk`, product `0` has strictly positive
revenue `0 < r (prefProduct σk 0)`. -/
theorem prefProduct_zero_pos_rev {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    {σk : Equiv.Perm (Fin (N + 1))} (hLk : 1 ≤ numPreferred σk) :
    0 < r (prefProduct σk 0) := by
  let ℓ₀ : Fin (numPreferred σk) := ⟨0, hLk⟩
  have hcast : (0 : Fin (numPreferred σk + 1)) = ℓ₀.castSucc := Fin.ext rfl
  have hne : prefProduct σk 0 ≠ Fin.last N := by
    rw [hcast]
    exact prefProduct_castSucc_ne_last σk ℓ₀
  have hlt : (prefProduct σk 0).val < N := by
    have := (prefProduct σk 0).isLt
    have hval : (prefProduct σk 0).val ≠ N := fun hv ↦ hne (Fin.ext hv)
    omega
  have hcastProd : prefProduct σk 0 = Fin.castSucc ⟨(prefProduct σk 0).val, hlt⟩ := Fin.ext rfl
  rw [hcastProd]
  exact hr.pos _

/-- Under `IsAssortmentRevenue r` and `1 ≤ numPreferred σk`, there are at least two distinct
considered revenues (`2 ≤ (consideredRevenues r σk).card`). -/
theorem two_le_card_consideredRevenues {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    {σk : Equiv.Perm (Fin (N + 1))} (hLk : 1 ≤ numPreferred σk) :
    2 ≤ (consideredRevenues r σk).card := by
  classical
  have h0 : (0 : ℝ) ∈ consideredRevenues r σk := zero_mem_consideredRevenues hr σk
  have hpos : r (prefProduct σk 0) ∈ consideredRevenues r σk :=
    mem_consideredRevenues_iff.mpr ⟨0, rfl⟩
  have hne : r (prefProduct σk 0) ≠ 0 := (prefProduct_zero_pos_rev hr hLk).ne'
  have hsub : {0, r (prefProduct σk 0)} ⊆ consideredRevenues r σk := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have hcard : ({0, r (prefProduct σk 0)} : Finset ℝ).card = 2 := card_pair hne.symm
  exact hcard ▸ card_le_card hsub

/-- Under `IsAssortmentRevenue r` and `1 ≤ numPreferred σk`, `0 < maxConsideredRev r σk`. -/
theorem maxConsideredRev_pos {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    {σk : Equiv.Perm (Fin (N + 1))} (hLk : 1 ≤ numPreferred σk) :
    0 < maxConsideredRev r σk :=
  (prefProduct_zero_pos_rev hr hLk).trans_le (le_maxConsideredRev r σk 0)

/-- Under `IsAssortmentRevenue r` and `1 ≤ numPreferred σk`, `maxConsideredRev r σk` is attained
by a strictly preferred product index `ℓHat : Fin (numPreferred σk)`. -/
theorem exists_prefProduct_castSucc_eq_maxConsideredRev {N : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : IsAssortmentRevenue r) {σk : Equiv.Perm (Fin (N + 1))} (hLk : 1 ≤ numPreferred σk) :
    ∃ ℓHat : Fin (numPreferred σk), r (prefProduct σk ℓHat.castSucc) = maxConsideredRev r σk := by
  obtain ⟨ℓ, hℓ⟩ := exists_prefProduct_eq_maxConsideredRev r σk
  refine Fin.lastCases ?_ (fun ℓHat hℓHat ↦ ⟨ℓHat, hℓHat⟩) ℓ hℓ
  intro hlast
  rw [prefProduct_last, hr.last_eq_zero] at hlast
  exact absurd hlast.symm (maxConsideredRev_pos hr hLk).ne'

/-- Chain-constrained feasible set $\Delta_k$ for the reformulated inner dual problem:
nonnegative monotone vectors `δ : Fin (numPreferred σk + 1) → ℝ` bounded above by
`maxConsideredRev r σk`. -/
def ChainDualFeasible {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1))) :
    Set (Fin (numPreferred σk + 1) → ℝ) :=
  {δ | 0 ≤ δ 0 ∧ Monotone δ ∧ δ (Fin.last (numPreferred σk)) ≤ maxConsideredRev r σk}

lemma chainDualFeasible_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1))) :
    ChainDualFeasible r σk =
      {δ | 0 ≤ δ 0 ∧ Monotone δ ∧ δ (Fin.last (numPreferred σk)) ≤ maxConsideredRev r σk} := rfl

@[simp, grind =]
lemma mem_chainDualFeasible_iff {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    {δ : Fin (numPreferred σk + 1) → ℝ} :
    δ ∈ ChainDualFeasible r σk ↔
      0 ≤ δ 0 ∧ Monotone δ ∧ δ (Fin.last (numPreferred σk)) ≤ maxConsideredRev r σk := .rfl

/-- Every coordinate of `δ ∈ ChainDualFeasible r σk` is nonnegative. -/
theorem ChainDualFeasible.nonneg {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    {δ : Fin (numPreferred σk + 1) → ℝ} (hδ : δ ∈ ChainDualFeasible r σk)
    (ℓ : Fin (numPreferred σk + 1)) :
    0 ≤ δ ℓ :=
  hδ.1.trans (hδ.2.1 (Fin.zero_le ℓ))

/-- Every coordinate of `δ ∈ ChainDualFeasible r σk` is at most `maxConsideredRev r σk`. -/
theorem ChainDualFeasible.le_maxConsideredRev {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk) (ℓ : Fin (numPreferred σk + 1)) :
    δ ℓ ≤ maxConsideredRev r σk :=
  (hδ.2.1 (Fin.le_last ℓ)).trans hδ.2.2

/-- Under `IsAssortmentRevenue r`, `ChainDualFeasible r σk` is nonempty (witnessed by `0`). -/
theorem chainDualFeasible_nonempty {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    (σk : Equiv.Perm (Fin (N + 1))) :
    (ChainDualFeasible r σk).Nonempty :=
  ⟨0, le_rfl, fun _ _ _ ↦ le_rfl, maxConsideredRev_nonneg hr σk⟩

/-- Reformulated inner dual objective $J_k(x, \delta)$:
$\delta_{L_k+1} + \sum_{\ell=1}^{L_k} (\max\{0, r_{i_{k,\ell}} - \delta_\ell\} - (\delta_{\ell+1} -
\delta_\ell)) x_{i_{k,\ell}}$. -/
def chainDualObj {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) (δ : Fin (numPreferred σk + 1) → ℝ) : ℝ :=
  δ (Fin.last (numPreferred σk)) +
    ∑ ℓ : Fin (numPreferred σk),
      (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) - (δ ℓ.succ - δ ℓ.castSucc)) *
        x (prefProduct σk ℓ.castSucc)

lemma chainDualObj_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) (δ : Fin (numPreferred σk + 1) → ℝ) :
    chainDualObj r σk x δ =
      δ (Fin.last (numPreferred σk)) +
        ∑ ℓ : Fin (numPreferred σk),
          (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) - (δ ℓ.succ - δ ℓ.castSucc)) *
            x (prefProduct σk ℓ.castSucc) := rfl

@[simp, grind =]
lemma chainDualObj_apply {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) (δ : Fin (numPreferred σk + 1) → ℝ) :
    chainDualObj r σk x δ =
      δ (Fin.last (numPreferred σk)) +
        ∑ ℓ : Fin (numPreferred σk),
          (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) - (δ ℓ.succ - δ ℓ.castSucc)) *
            x (prefProduct σk ℓ.castSucc) := rfl

/-- Chain cut `δ` dominates chain cut `δ'` if `chainDualObj r σk x δ ≤ chainDualObj r σk x δ'`
for all `x ∈ RelaxedAssortment N`, with strict inequality at some `xBar ∈ RelaxedAssortment N`. -/
def DominatesChainCut {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ δ' : Fin (numPreferred σk + 1) → ℝ) : Prop :=
  (∀ x ∈ RelaxedAssortment N, chainDualObj r σk x δ ≤ chainDualObj r σk x δ') ∧
    ∃ xBar ∈ RelaxedAssortment N, chainDualObj r σk xBar δ < chainDualObj r σk xBar δ'

lemma dominatesChainCut_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ δ' : Fin (numPreferred σk + 1) → ℝ) :
    DominatesChainCut r σk δ δ' =
      ((∀ x ∈ RelaxedAssortment N, chainDualObj r σk x δ ≤ chainDualObj r σk x δ') ∧
        ∃ xBar ∈ RelaxedAssortment N, chainDualObj r σk xBar δ < chainDualObj r σk xBar δ') := rfl

@[simp, grind =]
lemma dominatesChainCut_iff {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    {δ δ' : Fin (numPreferred σk + 1) → ℝ} :
    DominatesChainCut r σk δ δ' ↔
      (∀ x ∈ RelaxedAssortment N, chainDualObj r σk x δ ≤ chainDualObj r σk x δ') ∧
        ∃ xBar ∈ RelaxedAssortment N, chainDualObj r σk xBar δ < chainDualObj r σk xBar δ' := .rfl

/-- `δ ∈ ChainDualFeasible r σk` is a Pareto cut in the chain-constrained formulation if no
`δ' ∈ ChainDualFeasible r σk` dominates it. -/
def IsParetoChainCut {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) : Prop :=
  δ ∈ ChainDualFeasible r σk ∧
    ¬ ∃ δ' ∈ ChainDualFeasible r σk, DominatesChainCut r σk δ' δ

lemma isParetoChainCut_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    IsParetoChainCut r σk δ =
      (δ ∈ ChainDualFeasible r σk ∧
        ¬ ∃ δ' ∈ ChainDualFeasible r σk, DominatesChainCut r σk δ' δ) := rfl

@[simp, grind =]
lemma isParetoChainCut_iff {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    {δ : Fin (numPreferred σk + 1) → ℝ} :
    IsParetoChainCut r σk δ ↔
      δ ∈ ChainDualFeasible r σk ∧
        ¬ ∃ δ' ∈ ChainDualFeasible r σk, DominatesChainCut r σk δ' δ := .rfl

/-- No chain cut dominates itself. -/
theorem DominatesChainCut.irrefl {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    ¬ DominatesChainCut r σk δ δ := by
  rintro ⟨_, _, _, hlt⟩
  exact lt_irrefl _ hlt

/-- Dominance on chain cuts is transitive. -/
theorem DominatesChainCut.trans {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    {δ₁ δ₂ δ₃ : Fin (numPreferred σk + 1) → ℝ}
    (h₁₂ : DominatesChainCut r σk δ₁ δ₂) (h₂₃ : DominatesChainCut r σk δ₂ δ₃) :
    DominatesChainCut r σk δ₁ δ₃ := by
  refine ⟨fun x hx ↦ (h₁₂.1 x hx).trans (h₂₃.1 x hx), ?_⟩
  rcases h₁₂.2 with ⟨x₁, hx₁, hlt₁⟩
  exact ⟨x₁, hx₁, hlt₁.trans_le (h₂₃.1 x₁ hx₁)⟩

private lemma affineMap_chainDualObj_le_of_binary {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) (δ δ' : Fin (numPreferred σk + 1) → ℝ)
    (hbin : ∀ x ∈ BinaryAssortment N, chainDualObj r σk x δ ≤ chainDualObj r σk x δ') :
    ∀ x ∈ RelaxedAssortment N, chainDualObj r σk x δ ≤ chainDualObj r σk x δ' := by
  let S : Set (Fin (N + 1) → ℝ) := {x | chainDualObj r σk x δ ≤ chainDualObj r σk x δ'}
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have hx' : chainDualObj r σk x δ ≤ chainDualObj r σk x δ' := hx
    have hy' : chainDualObj r σk y δ ≤ chainDualObj r σk y δ' := hy
    have hlin : ∀ d : Fin (numPreferred σk + 1) → ℝ,
        chainDualObj r σk (a • x + b • y) d =
          a * chainDualObj r σk x d + b * chainDualObj r σk y d := fun d ↦ by
      simp only [chainDualObj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ha1 : a * d (Fin.last (numPreferred σk)) + b * d (Fin.last (numPreferred σk)) =
          d (Fin.last (numPreferred σk)) := by
        calc a * d (Fin.last (numPreferred σk)) + b * d (Fin.last (numPreferred σk))
          _ = (a + b) * d (Fin.last (numPreferred σk)) := by ring
          _ = d (Fin.last (numPreferred σk)) := by rw [hab, one_mul]
      have hsum :
          ∑ ℓ : Fin (numPreferred σk),
              (max 0 (r (prefProduct σk ℓ.castSucc) - d ℓ.castSucc) - (d ℓ.succ - d ℓ.castSucc)) *
                (a * x (prefProduct σk ℓ.castSucc) + b * y (prefProduct σk ℓ.castSucc)) =
            a * ∑ ℓ : Fin (numPreferred σk),
                (max 0 (r (prefProduct σk ℓ.castSucc) - d ℓ.castSucc) -
                  (d ℓ.succ - d ℓ.castSucc)) * x (prefProduct σk ℓ.castSucc) +
              b * ∑ ℓ : Fin (numPreferred σk),
                (max 0 (r (prefProduct σk ℓ.castSucc) - d ℓ.castSucc) -
                  (d ℓ.succ - d ℓ.castSucc)) * y (prefProduct σk ℓ.castSucc) := by
        simp only [mul_sum]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun ℓ _ ↦ by ring
      rw [hsum]
      linarith
    change chainDualObj r σk (a • x + b • y) δ ≤ chainDualObj r σk (a • x + b • y) δ'
    rw [hlin δ, hlin δ']
    exact add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
  have hsub : convexHull ℝ (BinaryAssortment N) ⊆ S := convexHull_min hbin hconv
  rw [convexHull_binaryAssortment] at hsub
  exact fun x hx ↦ hsub hx

/-- Chain cut dominance over `RelaxedAssortment N` is equivalent to dominance over
`BinaryAssortment N`. -/
theorem dominatesChainCut_iff_binaryAssortment {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) (δ δ' : Fin (numPreferred σk + 1) → ℝ) :
    DominatesChainCut r σk δ δ' ↔
      (∀ x ∈ BinaryAssortment N, chainDualObj r σk x δ ≤ chainDualObj r σk x δ') ∧
        ∃ xBar ∈ BinaryAssortment N, chainDualObj r σk xBar δ < chainDualObj r σk xBar δ' := by
  constructor
  · rintro ⟨hle, xBar, hxBar, hlt⟩
    refine ⟨fun x hx ↦ hle x (binaryAssortment_subset_relaxedAssortment N hx), ?_⟩
    by_contra! hge
    have hge' := affineMap_chainDualObj_le_of_binary r σk δ' δ hge xBar hxBar
    exact not_lt_of_ge hge' hlt
  · rintro ⟨hbin, xBar, hxBar, hlt⟩
    exact ⟨affineMap_chainDualObj_le_of_binary r σk δ δ' hbin,
      ⟨xBar, binaryAssortment_subset_relaxedAssortment N hxBar, hlt⟩⟩

/-! ### 3. Equivalence of `(prob:dual)` and `(prob:dual_reform)` -/

/-- Maximum product revenue $\bar{r}^* = \max_{i} r_i$ across all products `i : Fin (N + 1)`. -/
def maxAllRev {N : ℕ} (r : Fin (N + 1) → ℝ) : ℝ :=
  univ.sup' univ_nonempty r

lemma maxAllRev_def {N : ℕ} (r : Fin (N + 1) → ℝ) :
    maxAllRev r = univ.sup' univ_nonempty r := rfl

/-- Every product revenue `r i` is bounded above by `maxAllRev r`. -/
theorem le_maxAllRev {N : ℕ} (r : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    r i ≤ maxAllRev r :=
  le_sup' r (mem_univ i)

/-- `maxConsideredRev r σk ≤ maxAllRev r`. -/
theorem maxConsideredRev_le_maxAllRev {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) :
    maxConsideredRev r σk ≤ maxAllRev r := by
  obtain ⟨ℓ, hℓ⟩ := exists_prefProduct_eq_maxConsideredRev r σk
  rw [← hℓ]
  exact le_maxAllRev r (prefProduct σk ℓ)

/-- Explicit dual cut $(\alpha, \beta, \gamma)$ constructed from a chain vector $\delta$ as in
Appendix C.1: $\gamma = \bar{r}^*$, $\alpha_\ell = \max\{0, r_{i_{k,\ell}} - \delta_\ell\}$ on
$\ell \le L_k$, $\beta_\ell = \delta_{\ell+1} - \delta_\ell$ for $\ell < L_k$,
$\beta_{L_k} = \bar{r}^* - \delta_{L_k}$, and $0$ beyond $L_k$. -/
noncomputable def dualCutOfChain {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) : DualCut N where
  alpha ℓ :=
    if hℓ : ℓ.val < numPreferred σk + 1 then
      max 0 (r (sortedProduct σk ℓ) - δ ⟨ℓ.val, hℓ⟩)
    else 0
  beta ℓ :=
    if hℓ : ℓ.val < numPreferred σk then
      δ ⟨ℓ.val + 1, Nat.succ_lt_succ hℓ⟩ - δ ⟨ℓ.val, Nat.lt_succ_of_lt hℓ⟩
    else if ℓ.val = numPreferred σk then
      maxAllRev r - δ (Fin.last (numPreferred σk))
    else 0
  gamma := maxAllRev r

lemma dualCutOfChain_alpha_of_lt {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) {ℓ : Fin (N + 1)} (hℓ : ℓ.val < numPreferred σk + 1) :
    (dualCutOfChain r σk δ).alpha ℓ = max 0 (r (sortedProduct σk ℓ) - δ ⟨ℓ.val, hℓ⟩) := by
  simp only [dualCutOfChain, hℓ, ↓reduceDIte]

lemma dualCutOfChain_alpha_of_ge {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) {ℓ : Fin (N + 1)} (hℓ : numPreferred σk + 1 ≤ ℓ.val) :
    (dualCutOfChain r σk δ).alpha ℓ = 0 := by
  simp only [dualCutOfChain, not_lt_of_ge hℓ, ↓reduceDIte]

lemma dualCutOfChain_beta_of_lt {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) {ℓ : Fin (N + 1)} (hℓ : ℓ.val < numPreferred σk) :
    (dualCutOfChain r σk δ).beta ℓ =
      δ ⟨ℓ.val + 1, Nat.succ_lt_succ hℓ⟩ - δ ⟨ℓ.val, Nat.lt_succ_of_lt hℓ⟩ := by
  simp only [dualCutOfChain, hℓ, ↓reduceDIte]

lemma dualCutOfChain_beta_of_eq {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) {ℓ : Fin (N + 1)} (hℓ : ℓ.val = numPreferred σk) :
    (dualCutOfChain r σk δ).beta ℓ = maxAllRev r - δ (Fin.last (numPreferred σk)) := by
  simp only [dualCutOfChain, hℓ, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]

lemma dualCutOfChain_beta_of_gt {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) {ℓ : Fin (N + 1)} (hℓ : numPreferred σk < ℓ.val) :
    (dualCutOfChain r σk δ).beta ℓ = 0 := by
  simp only [dualCutOfChain, not_lt_of_gt hℓ, ↓reduceDIte, hℓ.ne', ↓reduceIte]

@[simp]
lemma dualCutOfChain_gamma {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    (dualCutOfChain r σk δ).gamma = maxAllRev r := rfl

private lemma sum_Ici_dualCutOfChain_beta {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) (δ : Fin (numPreferred σk + 1) → ℝ)
    {ℓ : Fin (N + 1)} (hℓ : ℓ.val < numPreferred σk + 1) :
    ∑ ℓ' ∈ Ici ℓ, (dualCutOfChain r σk δ).beta ℓ' = maxAllRev r - δ ⟨ℓ.val, hℓ⟩ := by
  let L := numPreferred σk
  have hL_le : L ≤ N := numPreferred_le σk
  let g : ℕ → ℝ := fun m ↦ if hm : m < L + 1 then δ ⟨m, hm⟩ else maxAllRev r
  have hg_lt : ∀ m (hm : m < L + 1), g m = δ ⟨m, hm⟩ := fun m hm ↦ by simp only [g, hm, ↓reduceDIte]
  have hg_eq : g (L + 1) = maxAllRev r := by simp only [g, lt_self_iff_false, ↓reduceDIte]
  have hsum_nat : ∑ ℓ' ∈ Ici ℓ, (dualCutOfChain r σk δ).beta ℓ' =
      ∑ m ∈ Ico ℓ.val (N + 1),
        if hm : m < N + 1 then (dualCutOfChain r σk δ).beta ⟨m, hm⟩ else 0 := by
    refine sum_bij (fun ℓ' _ ↦ ℓ'.val) ?_ ?_ ?_ ?_
    · intro ℓ' hℓ'
      exact mem_Ico.mpr ⟨Fin.le_def.mp (mem_Ici.mp hℓ'), ℓ'.isLt⟩
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro m hm
      exact ⟨⟨m, (mem_Ico.mp hm).2⟩, mem_Ici.mpr (Fin.le_def.mpr (mem_Ico.mp hm).1), rfl⟩
    · intro ℓ' _
      simp [ℓ'.isLt]
  have hsplit : Ico ℓ.val (N + 1) = Ico ℓ.val (L + 1) ∪ Ico (L + 1) (N + 1) := by
    ext m
    simp only [mem_Ico, mem_union]
    omega
  have hdisj : Disjoint (Ico ℓ.val (L + 1)) (Ico (L + 1) (N + 1)) := by
    rw [disjoint_left]
    intro m hm1 hm2
    simp only [mem_Ico] at hm1 hm2
    omega
  have h1 :
      ∑ m ∈ Ico ℓ.val (L + 1),
          (if hm : m < N + 1 then (dualCutOfChain r σk δ).beta ⟨m, hm⟩ else 0) =
        ∑ m ∈ Ico ℓ.val (L + 1), (g (m + 1) - g m) := by
    refine sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ L := Nat.lt_succ_iff.mp (mem_Ico.mp hm).2
    have hm_ltN : m < N + 1 := by omega
    simp only [hm_ltN, ↓reduceDIte]
    rcases lt_or_eq_of_le hm_le with hlt | heq
    · rw [dualCutOfChain_beta_of_lt r σk δ hlt, hg_lt (m + 1) (Nat.succ_lt_succ hlt),
        hg_lt m (Nat.lt_succ_of_lt hlt)]
    · rw [dualCutOfChain_beta_of_eq r σk δ heq]
      have hgL1 : g (m + 1) = maxAllRev r := by rw [heq]; exact hg_eq
      have hgL : g m = δ (Fin.last L) := by
        rw [hg_lt m (by omega)]
        congr 1; exact Fin.ext heq
      rw [hgL1, hgL]
  have h2 :
      ∑ m ∈ Ico (L + 1) (N + 1),
          (if hm : m < N + 1 then (dualCutOfChain r σk δ).beta ⟨m, hm⟩ else 0) = 0 := by
    refine sum_eq_zero fun m hm ↦ ?_
    have hm_ltN : m < N + 1 := (mem_Ico.mp hm).2
    have hm_gtL : L < m := Nat.lt_of_succ_le (mem_Ico.mp hm).1
    simp only [hm_ltN, ↓reduceDIte]
    exact dualCutOfChain_beta_of_gt r σk δ hm_gtL
  rw [hsum_nat, hsplit, sum_union hdisj, h1, h2, add_zero,
    sum_Ico_sub_telescope g ℓ.val (L + 1) hℓ.le, hg_eq, hg_lt ℓ.val hℓ]

/-- **Proposition (`prop:reform_easy:feas`)**: under no extra hypothesis, if
`δ ∈ ChainDualFeasible r σk`, then `dualCutOfChain r σk δ ∈ DualCutFeasible r σk`. -/
theorem dualCutOfChain_mem_dualCutFeasible {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk) :
    dualCutOfChain r σk δ ∈ DualCutFeasible r σk := by
  rw [mem_dualCutFeasible_iff]
  refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ ⟨?_, ?_⟩⟩
  · by_cases hℓ : ℓ.val < numPreferred σk + 1
    · rw [dualCutOfChain_gamma, dualCutOfChain_alpha_of_lt r σk δ hℓ,
        sum_Ici_dualCutOfChain_beta r σk δ hℓ]
      have hmax := le_max_right (0 : ℝ) (r (sortedProduct σk ℓ) - δ ⟨ℓ.val, hℓ⟩)
      linarith
    · rw [dualCutOfChain_gamma, dualCutOfChain_alpha_of_ge r σk δ (not_lt.mp hℓ)]
      have hzero : ∑ ℓ' ∈ Ici ℓ, (dualCutOfChain r σk δ).beta ℓ' = 0 := by
        refine sum_eq_zero fun m hm ↦ ?_
        have hm_gt : numPreferred σk < m.val := by
          have h1 : ℓ.val ≤ m.val := Fin.le_def.mp (mem_Ici.mp hm)
          omega
        exact dualCutOfChain_beta_of_gt r σk δ hm_gt
      rw [hzero, add_zero, sub_zero]
      exact le_maxAllRev r (sortedProduct σk ℓ)
  · by_cases hℓ : ℓ.val < numPreferred σk + 1
    · rw [dualCutOfChain_alpha_of_lt r σk δ hℓ]
      exact le_max_left _ _
    · rw [dualCutOfChain_alpha_of_ge r σk δ (not_lt.mp hℓ)]
  · rcases lt_trichotomy ℓ.val (numPreferred σk) with hlt | heq | hgt
    · rw [dualCutOfChain_beta_of_lt r σk δ hlt, sub_nonneg]
      exact hδ.2.1 (Fin.mk_le_mk.mpr (Nat.le_succ ℓ.val))
    · rw [dualCutOfChain_beta_of_eq r σk δ heq, sub_nonneg]
      exact hδ.2.2.trans (maxConsideredRev_le_maxAllRev r σk)
    · rw [dualCutOfChain_beta_of_gt r σk δ hgt]

/-- **Proposition (`prop:reform_easy:obj`)**: under `IsAssortmentRevenue r` and
`δ ∈ ChainDualFeasible r σk`, for every `x ∈ RelaxedAssortment N`,
`chainDualObj r σk x δ = dualCutObj σk (dualCutOfChain r σk δ) x`. -/
theorem chainDualObj_eq_dualCutObj_dualCutOfChain {N : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : IsAssortmentRevenue r) (σk : Equiv.Perm (Fin (N + 1)))
    {δ : Fin (numPreferred σk + 1) → ℝ} (hδ : δ ∈ ChainDualFeasible r σk)
    {x : Fin (N + 1) → ℝ} (hx : x ∈ RelaxedAssortment N) :
    chainDualObj r σk x δ = dualCutObj σk (dualCutOfChain r σk δ) x := by
  let L := numPreferred σk
  have hL_lt : L < N + 1 := Nat.lt_succ_of_le (numPreferred_le σk)
  let ℓL : Fin (N + 1) := ⟨L, hL_lt⟩
  have hsp_last : sortedProduct σk ℓL = Fin.last N := sortedProduct_numPreferred σk
  have hIco_part : (univ : Finset (Fin (N + 1))) = Iio ℓL ∪ {ℓL} ∪ Ioi ℓL := by
    ext m
    simp only [mem_univ, mem_union, mem_Iio, mem_singleton, mem_Ioi, true_iff]
    rcases lt_trichotomy m ℓL with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
  have hdisj1 : Disjoint (Iio ℓL) {ℓL} := disjoint_singleton_right.mpr (by simp)
  have hdisj2 : Disjoint (Iio ℓL ∪ {ℓL}) (Ioi ℓL) :=
    disjoint_left.mpr fun m hm1 hm2 ↦ by
      simp only [mem_union, mem_Iio, mem_singleton] at hm1
      simp only [mem_Ioi] at hm2
      rcases hm1 with hlt | rfl
      · exact not_lt_of_ge hlt.le hm2
      · exact lt_irrefl _ hm2
  have hsum_split :
      ∑ ℓ : Fin (N + 1),
          ((dualCutOfChain r σk δ).alpha ℓ - (dualCutOfChain r σk δ).beta ℓ) *
            x (sortedProduct σk ℓ) =
        (∑ ℓ ∈ Iio ℓL,
            ((dualCutOfChain r σk δ).alpha ℓ - (dualCutOfChain r σk δ).beta ℓ) *
              x (sortedProduct σk ℓ)) +
          ((dualCutOfChain r σk δ).alpha ℓL - (dualCutOfChain r σk δ).beta ℓL) *
            x (sortedProduct σk ℓL) +
          ∑ ℓ ∈ Ioi ℓL,
            ((dualCutOfChain r σk δ).alpha ℓ - (dualCutOfChain r σk δ).beta ℓ) *
              x (sortedProduct σk ℓ) := by
    conv_lhs => rw [hIco_part, sum_union hdisj2, sum_union hdisj1, sum_singleton]
  have hhead :
      ∑ ℓ ∈ Iio ℓL,
          ((dualCutOfChain r σk δ).alpha ℓ - (dualCutOfChain r σk δ).beta ℓ) *
            x (sortedProduct σk ℓ) =
        ∑ ℓ : Fin L,
          (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) - (δ ℓ.succ - δ ℓ.castSucc)) *
            x (prefProduct σk ℓ.castSucc) := by
    refine sum_bij (fun ℓ hℓ ↦ ⟨ℓ.val, Fin.lt_def.mp (mem_Iio.mp hℓ)⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
    · intro ℓ _
      refine ⟨⟨ℓ.val, Nat.lt_trans ℓ.isLt hL_lt⟩, mem_Iio.mpr (Fin.lt_def.mpr ℓ.isLt),
        Fin.ext rfl⟩
    · intro ℓ hℓ
      have hℓ_lt : ℓ.val < L := Fin.lt_def.mp (mem_Iio.mp hℓ)
      have hα := dualCutOfChain_alpha_of_lt r σk δ (Nat.lt_succ_of_lt hℓ_lt)
      have hβ := dualCutOfChain_beta_of_lt r σk δ hℓ_lt
      have hsp : sortedProduct σk ℓ =
          prefProduct σk (⟨ℓ.val, hℓ_lt⟩ : Fin L).castSucc := by
        rw [prefProduct_def]
        congr 1
      rw [hα, hβ, hsp]
      rfl
  have hmid :
      ((dualCutOfChain r σk δ).alpha ℓL - (dualCutOfChain r σk δ).beta ℓL) *
          x (sortedProduct σk ℓL) =
        δ (Fin.last L) - maxAllRev r := by
    have hα : (dualCutOfChain r σk δ).alpha ℓL = 0 := by
      change (if h : ℓL.val < numPreferred σk + 1 then
          max 0 (r (sortedProduct σk ℓL) - δ ⟨ℓL.val, h⟩) else 0) = 0
      simp only [ℓL, L, Nat.lt_succ_self, ↓reduceDIte, hsp_last, hr.last_eq_zero, zero_sub]
      exact max_eq_left (neg_nonpos.mpr (ChainDualFeasible.nonneg hδ _))
    have hβ : (dualCutOfChain r σk δ).beta ℓL = maxAllRev r - δ (Fin.last L) :=
      dualCutOfChain_beta_of_eq r σk δ rfl
    rw [hα, hβ, hsp_last, hx.2]
    ring
  have htail :
      ∑ ℓ ∈ Ioi ℓL,
          ((dualCutOfChain r σk δ).alpha ℓ - (dualCutOfChain r σk δ).beta ℓ) *
            x (sortedProduct σk ℓ) = 0 := by
    refine sum_eq_zero fun ℓ hℓ ↦ ?_
    have hgt : L < ℓ.val := Fin.lt_def.mp (mem_Ioi.mp hℓ)
    rw [dualCutOfChain_alpha_of_ge r σk δ (Nat.succ_le_of_lt hgt),
      dualCutOfChain_beta_of_gt r σk δ hgt]
    ring
  rw [dualCutObj_def, dualCutOfChain_gamma, hsum_split, hhead, hmid, htail, chainDualObj_def]
  ring

/-- **Theorem (`thm:reform_easy`)**: every `δ ∈ ChainDualFeasible r σk` produces a dual-feasible
cut `c ∈ DualCutFeasible r σk` achieving the exact same objective value at every
`x ∈ RelaxedAssortment N`. -/
theorem thm_reform_easy {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    (σk : Equiv.Perm (Fin (N + 1))) {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk) :
    ∃ c ∈ DualCutFeasible r σk,
      ∀ x ∈ RelaxedAssortment N, chainDualObj r σk x δ = dualCutObj σk c x :=
  ⟨dualCutOfChain r σk δ, dualCutOfChain_mem_dualCutFeasible r σk hδ,
    fun _ hx ↦ chainDualObj_eq_dualCutObj_dualCutOfChain hr σk hδ hx⟩

/-- Cumulative tail value $\zeta_\ell = \gamma - \sum_{\ell' = \ell}^{N+1} \beta_{\ell'}$ used in
the reverse transformation from `(prob:dual)` to `(prob:dual_reform)`. -/
def dualCutZeta {N : ℕ} (c : DualCut N) (ℓ : ℕ) : ℝ :=
  c.gamma - ∑ ℓ' : Fin (N + 1), if ℓ ≤ ℓ'.val then c.beta ℓ' else 0

lemma dualCutZeta_def {N : ℕ} (c : DualCut N) (ℓ : ℕ) :
    dualCutZeta c ℓ = c.gamma - ∑ ℓ' : Fin (N + 1), if ℓ ≤ ℓ'.val then c.beta ℓ' else 0 := rfl

lemma dualCutZeta_eq_sub_sum_Ici {N : ℕ} (c : DualCut N) (ℓ : Fin (N + 1)) :
    dualCutZeta c ℓ.val = c.gamma - ∑ ℓ' ∈ Ici ℓ, c.beta ℓ' := by
  rw [dualCutZeta_def, ← sum_filter]
  congr 2; ext ℓ'; simp only [mem_filter, mem_univ, true_and, mem_Ici]; rfl

lemma dualCutZeta_last_succ {N : ℕ} (c : DualCut N) :
    dualCutZeta c (N + 1) = c.gamma := by
  rw [dualCutZeta_def]
  have hzero : ∑ ℓ' : Fin (N + 1), (if N + 1 ≤ ℓ'.val then c.beta ℓ' else 0) = 0 := by
    refine sum_eq_zero fun ℓ' _ ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt ℓ'.isLt))
  rw [hzero, sub_zero]


lemma dualCutZeta_succ_sub {N : ℕ} (c : DualCut N) (ℓ : Fin (N + 1)) :
    dualCutZeta c (ℓ.val + 1) - dualCutZeta c ℓ.val = c.beta ℓ := by
  rw [dualCutZeta_def, dualCutZeta_def]
  have hdiff :
      ∑ ℓ' : Fin (N + 1), (if ℓ.val ≤ ℓ'.val then c.beta ℓ' else 0) -
        ∑ ℓ' : Fin (N + 1), (if ℓ.val + 1 ≤ ℓ'.val then c.beta ℓ' else 0) = c.beta ℓ := by
    rw [← sum_sub_distrib, sum_eq_single ℓ]
    · simp
    · intro ℓ' _ hne
      have hne' : ℓ'.val ≠ ℓ.val := fun h ↦ hne (Fin.ext h)
      by_cases hle : ℓ.val ≤ ℓ'.val
      · have hsucc : ℓ.val + 1 ≤ ℓ'.val := by omega
        simp [hle, hsucc]
      · have hnot : ¬ (ℓ.val + 1 ≤ ℓ'.val) := by omega
        simp [hle, hnot]
    · intro hnot; exact absurd (mem_univ ℓ) hnot
  linarith

lemma dualCutZeta_monotone_of_nonneg {N : ℕ} {c : DualCut N} (hc : ∀ ℓ, 0 ≤ c.beta ℓ) :
    Monotone (dualCutZeta c) := by
  intro a b hab
  rw [dualCutZeta_def, dualCutZeta_def, sub_le_sub_iff_left]
  refine sum_le_sum fun ℓ' _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hab.trans h1) h2
  · exact hc ℓ'
  · exact le_rfl

/-- Explicit chain vector $\delta_\ell = \max\{\min\{\zeta_\ell, \bar{r}_k\}, 0\}$ constructed
from a dual cut `c : DualCut N` as in Appendix C.2. -/
noncomputable def chainOfDualCut {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (c : DualCut N) (ℓ : Fin (numPreferred σk + 1)) : ℝ :=
  max (min (dualCutZeta c ℓ.val) (maxConsideredRev r σk)) 0

lemma chainOfDualCut_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (c : DualCut N) (ℓ : Fin (numPreferred σk + 1)) :
    chainOfDualCut r σk c ℓ =
      max (min (dualCutZeta c ℓ.val) (maxConsideredRev r σk)) 0 := rfl

@[simp, grind =]
lemma chainOfDualCut_apply {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (c : DualCut N) (ℓ : Fin (numPreferred σk + 1)) :
    chainOfDualCut r σk c ℓ =
      max (min (dualCutZeta c ℓ.val) (maxConsideredRev r σk)) 0 := rfl

/-- **Proposition (`prop:reform_hard:feas`)**: under `IsAssortmentRevenue r`, if
`c ∈ DualCutFeasible r σk`, then `chainOfDualCut r σk c ∈ ChainDualFeasible r σk`. -/
theorem chainOfDualCut_mem_chainDualFeasible {N : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : IsAssortmentRevenue r) (σk : Equiv.Perm (Fin (N + 1))) {c : DualCut N}
    (hc : c ∈ DualCutFeasible r σk) :
    chainOfDualCut r σk c ∈ ChainDualFeasible r σk := by
  rw [mem_chainDualFeasible_iff]
  refine ⟨le_max_right _ _, fun ℓ₁ ℓ₂ hle ↦ ?_, ?_⟩
  · simp only [chainOfDualCut_apply]
    have hζ := dualCutZeta_monotone_of_nonneg (fun ℓ ↦ (hc.2 ℓ).2) (Fin.le_def.mp hle)
    exact max_le_max_right 0 (min_le_min_right _ hζ)
  · simp only [chainOfDualCut_apply]
    exact max_le (min_le_right _ _) (maxConsideredRev_nonneg hr σk)

private lemma claim_back_from_travel_step {N : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : IsAssortmentRevenue r) (σk : Equiv.Perm (Fin (N + 1))) {c : DualCut N}
    (hc : c ∈ DualCutFeasible r σk) (ℓ : Fin (numPreferred σk)) :
    let ζ := dualCutZeta c;
    let δ := chainOfDualCut r σk c;
    let rBar := maxConsideredRev r σk;
    -(max (ζ (ℓ.val + 1) - rBar) 0 - max (ζ ℓ.val - rBar) 0) ≤
      (max 0 (r (prefProduct σk ℓ.castSucc) - ζ ℓ.val) - (ζ (ℓ.val + 1) - ζ ℓ.val)) -
        (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) -
          (δ ℓ.succ - δ ℓ.castSucc)) := by
  intro ζ δ rBar
  have hζ_le : ζ ℓ.val ≤ ζ (ℓ.val + 1) :=
    dualCutZeta_monotone_of_nonneg (fun m ↦ (hc.2 m).2) (Nat.le_succ ℓ.val)
  have hr_le : r (prefProduct σk ℓ.castSucc) ≤ rBar := le_maxConsideredRev r σk ℓ.castSucc
  have hr0 : 0 ≤ r (prefProduct σk ℓ.castSucc) := hr.nonneg _
  have hrBar0 : 0 ≤ rBar := maxConsideredRev_nonneg hr σk
  have hδ0 : δ ℓ.castSucc = max (min (ζ ℓ.val) rBar) 0 := rfl
  have hδ1 : δ ℓ.succ = max (min (ζ (ℓ.val + 1)) rBar) 0 := rfl
  rcases lt_or_ge rBar (ζ ℓ.val) with hgt | hle
  · have hlt1 : rBar < ζ (ℓ.val + 1) := hgt.trans_le hζ_le
    have hδ0' : δ ℓ.castSucc = rBar := by
      rw [hδ0, min_eq_right hgt.le, max_eq_left hrBar0]
    have hδ1' : δ ℓ.succ = rBar := by
      rw [hδ1, min_eq_right hlt1.le, max_eq_left hrBar0]
    rw [hδ0', hδ1', max_eq_left (sub_nonpos.mpr hr_le),
      max_eq_left (sub_nonpos.mpr (hr_le.trans hgt.le)),
      max_eq_left (sub_nonneg.mpr hlt1.le), max_eq_left (sub_nonneg.mpr hgt.le)]
    linarith
  · rcases lt_or_ge (ζ ℓ.val) 0 with hneg0 | hnonneg0
    · have hδ0' : δ ℓ.castSucc = 0 := by
        rw [hδ0, min_eq_left hle, max_eq_right hneg0.le]
      have hm1 : max 0 (r (prefProduct σk ℓ.castSucc) - 0) = r (prefProduct σk ℓ.castSucc) := by
        rw [sub_zero]; exact max_eq_right hr0
      have hm2 : max 0 (r (prefProduct σk ℓ.castSucc) - ζ ℓ.val) =
          r (prefProduct σk ℓ.castSucc) - ζ ℓ.val :=
        max_eq_right (sub_nonneg.mpr (hneg0.le.trans hr0))
      have hm3 : max (ζ ℓ.val - rBar) 0 = 0 :=
        max_eq_right (sub_nonpos.mpr (hle.trans le_rfl))
      rw [hδ0', hm1, hm2, hm3]
      have hδ1_le : δ ℓ.succ ≤ rBar := by
        rw [hδ1]; exact max_le (min_le_right _ _) hrBar0
      have h1 : ζ (ℓ.val + 1) - δ ℓ.succ ≤ max (ζ (ℓ.val + 1) - rBar) 0 := by
        rcases le_or_gt rBar (ζ (ℓ.val + 1)) with h1 | h1
        · have hδ1' : δ ℓ.succ = rBar := by
            rw [hδ1, min_eq_right h1, max_eq_left hrBar0]
          rw [hδ1', max_eq_left (sub_nonneg.mpr h1)]
        · have hδ1' : δ ℓ.succ = max (ζ (ℓ.val + 1)) 0 := by
            rw [hδ1, min_eq_left h1.le]
          rw [hδ1', max_eq_right (sub_nonpos.mpr h1.le)]
          have : 0 ≤ max (ζ (ℓ.val + 1)) 0 := le_max_right _ _
          have : ζ (ℓ.val + 1) ≤ max (ζ (ℓ.val + 1)) 0 := le_max_left _ _
          linarith
      linarith
    · have hδ0' : δ ℓ.castSucc = ζ ℓ.val := by
        rw [hδ0, min_eq_left hle, max_eq_left hnonneg0]
      rw [hδ0', max_eq_right (sub_nonpos.mpr hle)]
      rcases lt_or_ge rBar (ζ (ℓ.val + 1)) with hgt1 | hle1
      · have hδ1' : δ ℓ.succ = rBar := by
          rw [hδ1, min_eq_right hgt1.le, max_eq_left hrBar0]
        rw [hδ1', max_eq_left (sub_nonneg.mpr hgt1.le)]
        linarith
      · have hδ1' : δ ℓ.succ = ζ (ℓ.val + 1) := by
          rw [hδ1, min_eq_left hle1, max_eq_left (hnonneg0.trans hζ_le)]
        rw [hδ1', max_eq_right (sub_nonpos.mpr hle1)]
        linarith

/-- **Claim 1 (`claim:back_from_travel_1`)**: prefix telescopic bound comparing the relaxed dual
cut surrogate $\zeta$ against `chainOfDualCut r σk c`. -/
theorem claim_back_from_travel_1 {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    (σk : Equiv.Perm (Fin (N + 1))) {c : DualCut N} (hc : c ∈ DualCutFeasible r σk)
    {x : Fin (N + 1) → ℝ} (hx : x ∈ RelaxedAssortment N) :
    let ζ := dualCutZeta c;
    let δ := chainOfDualCut r σk c;
    let rBar := maxConsideredRev r σk;
    -max (ζ (numPreferred σk) - rBar) 0 ≤
      ∑ ℓ : Fin (numPreferred σk),
          (max 0 (r (prefProduct σk ℓ.castSucc) - ζ ℓ.val) - (ζ (ℓ.val + 1) - ζ ℓ.val)) *
            x (prefProduct σk ℓ.castSucc) -
        ∑ ℓ : Fin (numPreferred σk),
          (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) -
            (δ ℓ.succ - δ ℓ.castSucc)) * x (prefProduct σk ℓ.castSucc) := by
  intro ζ δ rBar
  let L := numPreferred σk
  have hstep :
      ∑ ℓ : Fin L,
          -(max (ζ (ℓ.val + 1) - rBar) 0 - max (ζ ℓ.val - rBar) 0) *
            x (prefProduct σk ℓ.castSucc) ≤
        ∑ ℓ : Fin L,
          ((max 0 (r (prefProduct σk ℓ.castSucc) - ζ ℓ.val) - (ζ (ℓ.val + 1) - ζ ℓ.val)) -
            (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) -
              (δ ℓ.succ - δ ℓ.castSucc))) * x (prefProduct σk ℓ.castSucc) :=
    sum_le_sum fun ℓ _ ↦
      mul_le_mul_of_nonneg_right (claim_back_from_travel_step hr σk hc ℓ) (hx.1 _).1
  have hmono_max : ∀ ℓ : Fin L,
      0 ≤ max (ζ (ℓ.val + 1) - rBar) 0 - max (ζ ℓ.val - rBar) 0 := fun ℓ ↦ by
    have hζ_le : ζ ℓ.val ≤ ζ (ℓ.val + 1) :=
      dualCutZeta_monotone_of_nonneg (fun m ↦ (hc.2 m).2) (Nat.le_succ ℓ.val)
    exact sub_nonneg.mpr (max_le_max_right 0 (sub_le_sub_right hζ_le rBar))
  have hx_bound :
      -∑ ℓ : Fin L, (max (ζ (ℓ.val + 1) - rBar) 0 - max (ζ ℓ.val - rBar) 0) ≤
        ∑ ℓ : Fin L,
          -(max (ζ (ℓ.val + 1) - rBar) 0 - max (ζ ℓ.val - rBar) 0) *
            x (prefProduct σk ℓ.castSucc) := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun ℓ _ ↦ ?_
    have hmul := mul_le_of_le_one_right (hmono_max ℓ) (hx.1 (prefProduct σk ℓ.castSucc)).2
    linarith
  have htele :
      ∑ ℓ : Fin L, (max (ζ (ℓ.val + 1) - rBar) 0 - max (ζ ℓ.val - rBar) 0) =
        max (ζ L - rBar) 0 - max (ζ 0 - rBar) 0 := by
    let g : ℕ → ℝ := fun m ↦ max (ζ m - rBar) 0
    have hbij : ∑ ℓ : Fin L, (g (ℓ.val + 1) - g ℓ.val) =
        ∑ m ∈ Ico 0 L, (g (m + 1) - g m) := by
      refine sum_bij (fun ℓ _ ↦ ℓ.val) ?_ ?_ ?_ ?_
      · intro ℓ _; exact mem_Ico.mpr ⟨Nat.zero_le _, ℓ.isLt⟩
      · intro a _ b _ hab; exact Fin.ext hab
      · intro m hm; exact ⟨⟨m, (mem_Ico.mp hm).2⟩, mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hbij, sum_Ico_sub_telescope g 0 L (Nat.zero_le L)]
  have h0 : 0 ≤ max (ζ 0 - rBar) 0 := le_max_right _ _
  have hcomb :
      ∑ ℓ : Fin L,
          ((max 0 (r (prefProduct σk ℓ.castSucc) - ζ ℓ.val) - (ζ (ℓ.val + 1) - ζ ℓ.val)) -
            (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) -
              (δ ℓ.succ - δ ℓ.castSucc))) * x (prefProduct σk ℓ.castSucc) =
        ∑ ℓ : Fin L,
            (max 0 (r (prefProduct σk ℓ.castSucc) - ζ ℓ.val) - (ζ (ℓ.val + 1) - ζ ℓ.val)) *
              x (prefProduct σk ℓ.castSucc) -
          ∑ ℓ : Fin L,
            (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) - (δ ℓ.succ - δ ℓ.castSucc)) *
              x (prefProduct σk ℓ.castSucc) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun ℓ _ ↦ by ring
  linarith

/-- **Claim 2 (`claim:back_from_travel_2`)**: tail telescopic bound comparing the relaxed dual
cut surrogate $\zeta$ against $\delta_{L_k+1}$. -/
theorem claim_back_from_travel_2 {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    (σk : Equiv.Perm (Fin (N + 1))) {c : DualCut N} (hc : c ∈ DualCutFeasible r σk)
    {x : Fin (N + 1) → ℝ} (hx : x ∈ RelaxedAssortment N) :
    let ζ := dualCutZeta c;
    let δ := chainOfDualCut r σk c;
    let rBar := maxConsideredRev r σk;
    let L := numPreferred σk;
    max (ζ L - rBar) 0 ≤
      c.gamma +
        (∑ ℓ ∈ Ici (⟨L, Nat.lt_succ_of_le (numPreferred_le σk)⟩ : Fin (N + 1)),
          (max 0 (r (sortedProduct σk ℓ) - ζ ℓ.val) - (ζ (ℓ.val + 1) - ζ ℓ.val)) *
            x (sortedProduct σk ℓ)) -
        δ (Fin.last L) := by
  intro ζ δ rBar L
  have hL_lt : L < N + 1 := Nat.lt_succ_of_le (numPreferred_le σk)
  let ℓL : Fin (N + 1) := ⟨L, hL_lt⟩
  have hspL : sortedProduct σk ℓL = Fin.last N := sortedProduct_numPreferred σk
  have hsplit : Ici ℓL = insert ℓL (Ioi ℓL) := by
    ext m; simp [le_iff_eq_or_lt]
  have hnotmem : ℓL ∉ Ioi ℓL := by simp
  have htermL :
      (max 0 (r (sortedProduct σk ℓL) - ζ ℓL.val) - (ζ (ℓL.val + 1) - ζ ℓL.val)) *
          x (sortedProduct σk ℓL) =
        max (ζ L) 0 - ζ (L + 1) := by
    rw [hspL, hr.last_eq_zero, hx.2, mul_one, zero_sub]
    have hmax : max 0 (-ζ L) + ζ L = max (ζ L) 0 := by
      rcases le_or_gt (ζ L) 0 with h | h
      · rw [max_eq_right h, max_eq_right (neg_nonneg.mpr h)]
        ring
      · rw [max_eq_left h.le, max_eq_left (neg_nonpos.mpr h.le)]
        ring
    change max 0 (-ζ L) - (ζ (L + 1) - ζ L) = max (ζ L) 0 - ζ (L + 1)
    linarith
  have htail :
      -(ζ (N + 1) - ζ (L + 1)) ≤
        ∑ ℓ ∈ Ioi ℓL,
          (max 0 (r (sortedProduct σk ℓ) - ζ ℓ.val) - (ζ (ℓ.val + 1) - ζ ℓ.val)) *
            x (sortedProduct σk ℓ) := by
    have h1 :
        ∑ ℓ ∈ Ioi ℓL, -(ζ (ℓ.val + 1) - ζ ℓ.val) * x (sortedProduct σk ℓ) ≤
          ∑ ℓ ∈ Ioi ℓL,
            (max 0 (r (sortedProduct σk ℓ) - ζ ℓ.val) - (ζ (ℓ.val + 1) - ζ ℓ.val)) *
              x (sortedProduct σk ℓ) := by
      refine sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right ?_ (hx.1 _).1
      linarith [le_max_left (0 : ℝ) (r (sortedProduct σk ℓ) - ζ ℓ.val)]
    have h2 :
        -∑ ℓ ∈ Ioi ℓL, (ζ (ℓ.val + 1) - ζ ℓ.val) ≤
          ∑ ℓ ∈ Ioi ℓL, -(ζ (ℓ.val + 1) - ζ ℓ.val) * x (sortedProduct σk ℓ) := by
      rw [← sum_neg_distrib]
      refine sum_le_sum fun ℓ _ ↦ ?_
      have hζ_le : 0 ≤ ζ (ℓ.val + 1) - ζ ℓ.val := by
        rw [dualCutZeta_succ_sub]; exact (hc.2 ℓ).2
      have hmul := mul_le_of_le_one_right hζ_le (hx.1 (sortedProduct σk ℓ)).2
      linarith
    have htele :
        ∑ ℓ ∈ Ioi ℓL, (ζ (ℓ.val + 1) - ζ ℓ.val) = ζ (N + 1) - ζ (L + 1) := by
      have hbij :
          ∑ ℓ ∈ Ioi ℓL, (ζ (ℓ.val + 1) - ζ ℓ.val) =
            ∑ m ∈ Ico (L + 1) (N + 1), (ζ (m + 1) - ζ m) := by
        refine sum_bij (fun ℓ _ ↦ ℓ.val) ?_ ?_ ?_ ?_
        · intro ℓ hℓ
          have hlt := Fin.lt_def.mp (mem_Ioi.mp hℓ)
          exact mem_Ico.mpr ⟨Nat.succ_le_of_lt hlt, ℓ.isLt⟩
        · intro a _ b _ hab; exact Fin.ext hab
        · intro m hm
          exact ⟨⟨m, (mem_Ico.mp hm).2⟩,
            mem_Ioi.mpr (Fin.lt_def.mpr (Nat.lt_of_succ_le (mem_Ico.mp hm).1)), rfl⟩
        · intro _ _; rfl
      rw [hbij, sum_Ico_sub_telescope ζ (L + 1) (N + 1) (Nat.succ_le_of_lt hL_lt)]
    linarith
  have hζN1 : ζ (N + 1) = c.gamma := dualCutZeta_last_succ c
  have hδL : δ (Fin.last L) = min (max (ζ L) 0) rBar := by
    change max (min (ζ L) rBar) 0 = min (max (ζ L) 0) rBar
    have hrBar0 : 0 ≤ rBar := maxConsideredRev_nonneg hr σk
    rcases le_or_gt (ζ L) 0 with h0 | h0
    · rw [min_eq_left (h0.trans hrBar0), max_eq_right h0, min_eq_left hrBar0]
    · rcases le_or_gt (ζ L) rBar with h1 | h1
      · have a1 : min (ζ L) rBar = ζ L := min_eq_left h1
        have a2 : max (ζ L) 0 = ζ L := max_eq_left h0.le
        rw [a1, a2]
        exact (min_eq_left h1).symm
      · have a1 : min (ζ L) rBar = rBar := min_eq_right h1.le
        have a2 : max (ζ L) 0 = ζ L := max_eq_left h0.le
        rw [a1, a2, max_eq_left hrBar0]
        exact (min_eq_right h1.le).symm
  have hmax_eq : max (ζ L) 0 - min (max (ζ L) 0) rBar = max (ζ L - rBar) 0 := by
    have hrBar0 : 0 ≤ rBar := maxConsideredRev_nonneg hr σk
    rcases le_or_gt (ζ L) 0 with h0 | h0
    · have hsub : ζ L - rBar ≤ 0 := by linarith
      rw [max_eq_right h0, min_eq_left hrBar0, sub_self, max_eq_right hsub]
    · rcases le_or_gt (ζ L) rBar with h1 | h1
      · have a2 : max (ζ L) 0 = ζ L := max_eq_left h0.le
        rw [a2, min_eq_left h1, sub_self, max_eq_right (sub_nonpos.mpr h1)]
      · have a2 : max (ζ L) 0 = ζ L := max_eq_left h0.le
        rw [a2, min_eq_right h1.le, max_eq_left (sub_nonneg.mpr h1.le)]
  rw [hsplit, sum_insert hnotmem, htermL]
  linarith

/-- **Proposition (`prop:reform_hard:obj`)**: under `IsAssortmentRevenue r`, for any
`c ∈ DualCutFeasible r σk` and `x ∈ RelaxedAssortment N`,
`chainDualObj r σk x (chainOfDualCut r σk c) ≤ dualCutObj σk c x`. -/
theorem chainDualObj_chainOfDualCut_le_dualCutObj {N : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : IsAssortmentRevenue r) (σk : Equiv.Perm (Fin (N + 1))) {c : DualCut N}
    (hc : c ∈ DualCutFeasible r σk) {x : Fin (N + 1) → ℝ} (hx : x ∈ RelaxedAssortment N) :
    chainDualObj r σk x (chainOfDualCut r σk c) ≤ dualCutObj σk c x := by
  let ζ := dualCutZeta c
  let δ := chainOfDualCut r σk c
  let L := numPreferred σk
  have hL_lt : L < N + 1 := Nat.lt_succ_of_le (numPreferred_le σk)
  let ℓL : Fin (N + 1) := ⟨L, hL_lt⟩
  have h_dual_ge :
      c.gamma +
          ∑ ℓ : Fin (N + 1),
            (max 0 (r (sortedProduct σk ℓ) - ζ ℓ.val) - (ζ (ℓ.val + 1) - ζ ℓ.val)) *
              x (sortedProduct σk ℓ) ≤
        dualCutObj σk c x := by
    rw [dualCutObj_def, add_le_add_iff_left]
    refine sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right ?_ (hx.1 _).1
    have hcon := hc.1 ℓ
    have hzeta := dualCutZeta_eq_sub_sum_Ici c ℓ
    have halpha : max 0 (r (sortedProduct σk ℓ) - ζ ℓ.val) ≤ c.alpha ℓ :=
      max_le (hc.2 ℓ).1 (by
        change r (sortedProduct σk ℓ) - dualCutZeta c ℓ.val ≤ c.alpha ℓ
        linarith)
    have hbeta : ζ (ℓ.val + 1) - ζ ℓ.val = c.beta ℓ := dualCutZeta_succ_sub c ℓ
    linarith
  have hpart : (univ : Finset (Fin (N + 1))) = Iio ℓL ∪ Ici ℓL := by
    ext m; simp [lt_or_ge]
  have hdisj : Disjoint (Iio ℓL) (Ici ℓL) :=
    disjoint_left.mpr fun m hm1 hm2 ↦ not_lt_of_ge (mem_Ici.mp hm2) (mem_Iio.mp hm1)
  have hhead :
      ∑ ℓ ∈ Iio ℓL,
          (max 0 (r (sortedProduct σk ℓ) - ζ ℓ.val) - (ζ (ℓ.val + 1) - ζ ℓ.val)) *
            x (sortedProduct σk ℓ) =
        ∑ ℓ : Fin L,
          (max 0 (r (prefProduct σk ℓ.castSucc) - ζ ℓ.val) - (ζ (ℓ.val + 1) - ζ ℓ.val)) *
            x (prefProduct σk ℓ.castSucc) := by
    refine sum_bij (fun ℓ hℓ ↦ ⟨ℓ.val, Fin.lt_def.mp (mem_Iio.mp hℓ)⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
    · intro ℓ _
      exact ⟨⟨ℓ.val, Nat.lt_trans ℓ.isLt hL_lt⟩, mem_Iio.mpr (Fin.lt_def.mpr ℓ.isLt),
        Fin.ext rfl⟩
    · intro ℓ hℓ
      have hℓ_lt : ℓ.val < L := Fin.lt_def.mp (mem_Iio.mp hℓ)
      have hsp : sortedProduct σk ℓ = prefProduct σk (⟨ℓ.val, hℓ_lt⟩ : Fin L).castSucc := by
        rw [prefProduct_def]; congr 1
      rw [hsp]
  have hsum_split :
      ∑ ℓ : Fin (N + 1),
          (max 0 (r (sortedProduct σk ℓ) - ζ ℓ.val) - (ζ (ℓ.val + 1) - ζ ℓ.val)) *
            x (sortedProduct σk ℓ) =
        ∑ ℓ : Fin L,
            (max 0 (r (prefProduct σk ℓ.castSucc) - ζ ℓ.val) - (ζ (ℓ.val + 1) - ζ ℓ.val)) *
              x (prefProduct σk ℓ.castSucc) +
          ∑ ℓ ∈ Ici ℓL,
            (max 0 (r (sortedProduct σk ℓ) - ζ ℓ.val) - (ζ (ℓ.val + 1) - ζ ℓ.val)) *
              x (sortedProduct σk ℓ) := by
    conv_lhs => rw [hpart, sum_union hdisj, hhead]
  have hc1 := claim_back_from_travel_1 hr σk hc hx
  have hc2 := claim_back_from_travel_2 hr σk hc hx
  dsimp only at hc1 hc2
  have hgoal : δ (Fin.last L) +
      ∑ ℓ : Fin L,
        (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) - (δ ℓ.succ - δ ℓ.castSucc)) *
          x (prefProduct σk ℓ.castSucc) ≤
    dualCutObj σk c x := by
    linarith [h_dual_ge, hsum_split, hc1, hc2]
  exact hgoal

/-- **Theorem (`thm:reform_hard`)**: under `IsAssortmentRevenue r`, every
`c ∈ DualCutFeasible r σk` produces a chain-feasible `δ ∈ ChainDualFeasible r σk` satisfying
`chainDualObj r σk x δ ≤ dualCutObj σk c x` for every `x ∈ RelaxedAssortment N`. -/
theorem thm_reform_hard {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    (σk : Equiv.Perm (Fin (N + 1))) {c : DualCut N} (hc : c ∈ DualCutFeasible r σk) :
    ∃ δ ∈ ChainDualFeasible r σk,
      ∀ x ∈ RelaxedAssortment N, chainDualObj r σk x δ ≤ dualCutObj σk c x :=
  ⟨chainOfDualCut r σk c, chainOfDualCut_mem_chainDualFeasible hr σk hc,
    fun _ hx ↦ chainDualObj_chainOfDualCut_le_dualCutObj hr σk hc hx⟩

/-- Optimality of a dual cut `c` for `(prob:dual)` at `xHat`. -/
def IsOptimalDualCut {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (xHat : Fin (N + 1) → ℝ) (c : DualCut N) : Prop :=
  c ∈ DualCutFeasible r σk ∧ IsMinOn (fun c' ↦ dualCutObj σk c' xHat) (DualCutFeasible r σk) c

lemma isOptimalDualCut_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (xHat : Fin (N + 1) → ℝ) (c : DualCut N) :
    IsOptimalDualCut r σk xHat c =
      (c ∈ DualCutFeasible r σk ∧
        IsMinOn (fun c' ↦ dualCutObj σk c' xHat) (DualCutFeasible r σk) c) := rfl

@[simp, grind =]
lemma isOptimalDualCut_iff {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    {xHat : Fin (N + 1) → ℝ} {c : DualCut N} :
    IsOptimalDualCut r σk xHat c ↔
      c ∈ DualCutFeasible r σk ∧
        IsMinOn (fun c' ↦ dualCutObj σk c' xHat) (DualCutFeasible r σk) c := .rfl

/-- Optimality of a chain cut `δ` for `(prob:dual_reform)` at `xHat`. -/
def IsOptimalChainCut {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (xHat : Fin (N + 1) → ℝ) (δ : Fin (numPreferred σk + 1) → ℝ) : Prop :=
  δ ∈ ChainDualFeasible r σk ∧ IsMinOn (chainDualObj r σk xHat) (ChainDualFeasible r σk) δ

lemma isOptimalChainCut_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (xHat : Fin (N + 1) → ℝ) (δ : Fin (numPreferred σk + 1) → ℝ) :
    IsOptimalChainCut r σk xHat δ =
      (δ ∈ ChainDualFeasible r σk ∧
        IsMinOn (chainDualObj r σk xHat) (ChainDualFeasible r σk) δ) := rfl

@[simp, grind =]
lemma isOptimalChainCut_iff {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    {xHat : Fin (N + 1) → ℝ} {δ : Fin (numPreferred σk + 1) → ℝ} :
    IsOptimalChainCut r σk xHat δ ↔
      δ ∈ ChainDualFeasible r σk ∧
        IsMinOn (chainDualObj r σk xHat) (ChainDualFeasible r σk) δ := .rfl

/-- For `xHat ∈ RelaxedAssortment N`, an optimal dual cut `c` achieves `innerValue r σk xHat`. -/
theorem IsOptimalDualCut.dualCutObj_eq_innerValue {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {xHat : Fin (N + 1) → ℝ} (hx : xHat ∈ RelaxedAssortment N)
    {c : DualCut N} (hc : IsOptimalDualCut r σk xHat c) :
    dualCutObj σk c xHat = innerValue r σk xHat := by
  obtain ⟨_, cStar, _, hcStar, _, _, hinf⟩ := inner_strong_duality r σk hx
  rw [innerValue_eq_sInf_dualCutObj r σk hx, hinf]
  exact le_antisymm (hc.2 hcStar) (csInf_le (bddBelow_dualCutObj r σk hx) ⟨c, hc.1, rfl⟩ |>.trans'
    (hinf ▸ le_rfl))

/-- For `hr : IsAssortmentRevenue r` and `x ∈ RelaxedAssortment N`, `innerValue r σk x` is a
lower bound on `chainDualObj r σk x δ` for all `δ ∈ ChainDualFeasible r σk`. -/
theorem innerValue_le_chainDualObj {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    (σk : Equiv.Perm (Fin (N + 1))) {x : Fin (N + 1) → ℝ} (hx : x ∈ RelaxedAssortment N)
    {δ : Fin (numPreferred σk + 1) → ℝ} (hδ : δ ∈ ChainDualFeasible r σk) :
    innerValue r σk x ≤ chainDualObj r σk x δ := by
  rw [chainDualObj_eq_dualCutObj_dualCutOfChain hr σk hδ hx, innerValue_eq_sInf_dualCutObj r σk hx]
  exact csInf_le (bddBelow_dualCutObj r σk hx) ⟨dualCutOfChain r σk δ,
    dualCutOfChain_mem_dualCutFeasible r σk hδ, rfl⟩

/-- **Exact optimal-value equivalence**: under `IsAssortmentRevenue r`, for every
`xHat ∈ RelaxedAssortment N`, the optimal objective value of `(prob:dual_reform)` equals
`innerValue r σk xHat`. -/
theorem sInf_chainDualObj_eq_innerValue {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    (σk : Equiv.Perm (Fin (N + 1))) {xHat : Fin (N + 1) → ℝ} (hx : xHat ∈ RelaxedAssortment N) :
    sInf (chainDualObj r σk xHat '' ChainDualFeasible r σk) = innerValue r σk xHat := by
  obtain ⟨yStar, cStar, _, hcStar, hEq, hsup, _⟩ := inner_strong_duality r σk hx
  have hle_all : ∀ δ ∈ ChainDualFeasible r σk, innerValue r σk xHat ≤ chainDualObj r σk xHat δ :=
    fun _ hδ ↦ innerValue_le_chainDualObj hr σk hx hδ
  have hbdd : BddBelow (chainDualObj r σk xHat '' ChainDualFeasible r σk) := by
    refine ⟨innerValue r σk xHat, ?_⟩
    rintro _ ⟨δ, hδ, rfl⟩
    exact hle_all δ hδ
  have hne : (chainDualObj r σk xHat '' ChainDualFeasible r σk).Nonempty :=
    (chainDualFeasible_nonempty hr σk).image _
  refine le_antisymm ?_ (le_csInf hne (by rintro _ ⟨δ, hδ, rfl⟩; exact hle_all δ hδ))
  have hc_le := chainDualObj_chainOfDualCut_le_dualCutObj hr σk hcStar hx
  have hmem := chainOfDualCut_mem_chainDualFeasible hr σk hcStar
  calc sInf (chainDualObj r σk xHat '' ChainDualFeasible r σk)
    _ ≤ chainDualObj r σk xHat (chainOfDualCut r σk cStar) := csInf_le hbdd ⟨_, hmem, rfl⟩
    _ ≤ dualCutObj σk cStar xHat := hc_le
    _ = innerValue r σk xHat := by rw [hsup, hEq]

/-- **Equivalence Theorem (`thm:reform`)**: under `IsAssortmentRevenue r`, for any
`xHat ∈ RelaxedAssortment N` and any optimal chain cut `δ` for `(prob:dual_reform)` at `xHat`,
`c := dualCutOfChain r σk δ` is optimal for `(prob:dual)` at `xHat` (attaining
`innerValue r σk xHat`), preserves the cut value `chainDualObj r σk x δ = dualCutObj σk c x` for
all `x ∈ RelaxedAssortment N`, and preserves Pareto optimality
(`IsParetoChainCut r σk δ → IsParetoDualCut r σk c`). -/
theorem thm_reform {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    (σk : Equiv.Perm (Fin (N + 1))) {xHat : Fin (N + 1) → ℝ} (hxHat : xHat ∈ RelaxedAssortment N)
    {δ : Fin (numPreferred σk + 1) → ℝ} (hopt : IsOptimalChainCut r σk xHat δ) :
    let c := dualCutOfChain r σk δ
    IsOptimalDualCut r σk xHat c ∧
      dualCutObj σk c xHat = innerValue r σk xHat ∧
      (∀ x ∈ RelaxedAssortment N, chainDualObj r σk x δ = dualCutObj σk c x) ∧
      (IsParetoChainCut r σk δ → IsParetoDualCut r σk c) := by
  intro c
  have hc_feas : c ∈ DualCutFeasible r σk := dualCutOfChain_mem_dualCutFeasible r σk hopt.1
  have hobj_eq : ∀ x ∈ RelaxedAssortment N, chainDualObj r σk x δ = dualCutObj σk c x :=
    fun _ hx ↦ chainDualObj_eq_dualCutObj_dualCutOfChain hr σk hopt.1 hx
  have hc_min : IsMinOn (fun c' ↦ dualCutObj σk c' xHat) (DualCutFeasible r σk) c := by
    intro c' hc'
    have hδ' := chainOfDualCut_mem_chainDualFeasible hr σk hc'
    have hle1 : chainDualObj r σk xHat δ ≤ chainDualObj r σk xHat (chainOfDualCut r σk c') :=
      hopt.2 hδ'
    have hle2 := chainDualObj_chainOfDualCut_le_dualCutObj hr σk hc' hxHat
    change dualCutObj σk c xHat ≤ dualCutObj σk c' xHat
    linarith [hobj_eq xHat hxHat]
  have hc_opt : IsOptimalDualCut r σk xHat c := ⟨hc_feas, hc_min⟩
  have hc_val : dualCutObj σk c xHat = innerValue r σk xHat :=
    hc_opt.dualCutObj_eq_innerValue hxHat
  refine ⟨hc_opt, hc_val, hobj_eq, fun hpareto ↦ ⟨hc_feas, ?_⟩⟩
  rintro ⟨c', hc', hc'dom⟩
  have hδ'feas : chainOfDualCut r σk c' ∈ ChainDualFeasible r σk :=
    chainOfDualCut_mem_chainDualFeasible hr σk hc'
  have hδ'dom : DominatesChainCut r σk (chainOfDualCut r σk c') δ := by
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · exact (chainDualObj_chainOfDualCut_le_dualCutObj hr σk hc' hx).trans
        ((hc'dom.1 x hx).trans_eq (hobj_eq x hx).symm)
    · obtain ⟨xBar, hxBar, hlt⟩ := hc'dom.2
      refine ⟨xBar, hxBar, ?_⟩
      exact (chainDualObj_chainOfDualCut_le_dualCutObj hr σk hc' hxBar).trans_lt
        (hlt.trans_eq (hobj_eq xBar hxBar).symm)
  exact hpareto.2 ⟨chainOfDualCut r σk c', hδ'feas, hδ'dom⟩


end Papers.arxiv_2510_00850
