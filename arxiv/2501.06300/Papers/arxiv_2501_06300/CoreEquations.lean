module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
José Ramón Pareja Monturiol, Alejandro Pozas-Kerstjens, and David Pérez-García,
"Tensorization of neural networks for improved privacy and interpretability",
arXiv:2501.06300 (v3; SciPost Phys. Core 8, 095 (2025), DOI: 10.21468/SciPostPhysCore.8.4.095),
https://arxiv.org/abs/2501.06300. Original paper copyright (c) 2025-2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Rank

/-!
# Tensor-Train Unfolding Factorizations and Core Determining Equations (CDEs)

Formalization of the tensor-train notation, prefix/suffix unfolding index algebra, low-rank
unfolding factorizations, and the Core Determining Equations (CDEs) characterizing tensor-train
cores from unfolding column-space factors, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2501.06300».PrefixIdx`, `Papers.«arxiv-2501.06300».SuffixIdx`,
  `Papers.«arxiv-2501.06300».prefixStepEquiv`, `Papers.«arxiv-2501.06300».suffixStepEquiv`,
  `Papers.«arxiv-2501.06300».prefixIdxOneEquiv`, `Papers.«arxiv-2501.06300».suffixIdxLastEquiv`,
  `Papers.«arxiv-2501.06300».spliceIdx_prefixStepEquiv_symm`,
  `Papers.«arxiv-2501.06300».prefixUnfolding_prefixStepEquiv_symm`.
* `Papers.«arxiv-2501.06300».prefixUnfoldingFactor`,
  `Papers.«arxiv-2501.06300».suffixUnfoldingFactor`,
  `Papers.«arxiv-2501.06300».prefixUnfoldingFactor_eq_prefixMat`,
  `Papers.«arxiv-2501.06300».suffixUnfoldingFactor_eq_suffixMat`,
  `Papers.«arxiv-2501.06300».prefixUnfolding_eval_eq_mul`,
  `Papers.«arxiv-2501.06300».prefixUnfoldingFactor_succ`.
* `Papers.«arxiv-2501.06300».SatisfiesCDE`, `Papers.«arxiv-2501.06300».satisfiesCDE_def`,
  `Papers.«arxiv-2501.06300».satisfiesCDE_iff`,
  `Papers.«arxiv-2501.06300».prefixUnfoldingFactor_eq_of_satisfiesCDE`,
  `Papers.«arxiv-2501.06300».eval_eq_of_satisfiesCDE`,
  `Papers.«arxiv-2501.06300».exists_satisfiesCDE`,
  `Papers.«arxiv-2501.06300».existsUnique_satisfiesCDE_of_mulVec_injective`,
  `Papers.«arxiv-2501.06300».mulVec_injective_of_range_eq_and_rank_eq`,
  `Papers.«arxiv-2501.06300».existsUnique_satisfiesCDE_of_hasTTRank`.
* `Papers.«arxiv-2501.06300».erratum1_cde_nonunique_fin_two`,
  `Papers.«arxiv-2501.06300».exists_unique_cde_witness_fin_three`.

## Source correspondence

Corresponds to `tensorization.tex` (`arXiv:2501.06300v3`, SciPost
Phys. Core 8, 095 (2025)), Section 1.3 and Section 2.1:
* Unfolding index groupings and matricizations:
  `PrefixIdx`, `SuffixIdx`, `prefixStepEquiv`, `suffixStepEquiv`, `prefixIdxOneEquiv`,
  `suffixIdxLastEquiv`, `spliceIdx_prefixStepEquiv_symm`, `prefixUnfolding_prefixStepEquiv_symm`.
* Low-rank unfolding factorization (eq. (2.1)):
  `prefixUnfoldingFactor`, `suffixUnfoldingFactor`, `prefixUnfolding_eval_eq_mul`,
  `prefixUnfoldingFactor_succ`.
* Core Determining Equations (Proposition 2.1, eqs. (2.4)–(2.5)):
  `SatisfiesCDE`, `eval_eq_of_satisfiesCDE`, `exists_satisfiesCDE`,
  `existsUnique_satisfiesCDE_of_mulVec_injective`, `mulVec_injective_of_range_eq_and_rank_eq`,
  `existsUnique_satisfiesCDE_of_hasTTRank`, and `erratum1_cde_nonunique_fin_two`.
-/

@[expose] public section

namespace Papers.arxiv_2501_06300

open TensorTrain

/-! ### 1. Prefix and suffix unfolding index algebra -/

section IndexAlgebra

variable {d : ℕ} {n : Fin d → ℕ}

/-- Multi-index type on the prefix modes `{q : Fin d // q.1 < k}`. -/
abbrev PrefixIdx (d : ℕ) (n : Fin d → ℕ) (k : ℕ) : Type :=
  (q : {q : Fin d // q.1 < k}) → Fin (n q.1)

/-- Multi-index type on the suffix modes `{q : Fin d // k ≤ q.1}`. -/
abbrev SuffixIdx (d : ℕ) (n : Fin d → ℕ) (k : ℕ) : Type :=
  (q : {q : Fin d // k ≤ q.1}) → Fin (n q.1)

/-- Canonical equivalence splitting a `(k + 1)`-prefix multi-index into a `k`-prefix multi-index
and the `k`-th mode index, for `k < d`. -/
def prefixStepEquiv (k : ℕ) (hk : k < d) :
    PrefixIdx d n (k + 1) ≃ PrefixIdx d n k × Fin (n ⟨k, hk⟩) where
  toFun u := (fun q ↦ u ⟨q.1, Nat.lt_succ_of_lt q.2⟩, u ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩)
  invFun ux q :=
    if h : q.1.1 < k then ux.1 ⟨q.1, h⟩
    else Fin.cast (congr_arg n (Fin.ext (show k = q.1.1 by have := q.2; omega))) ux.2
  left_inv u := funext fun ⟨q, hq⟩ ↦ by
    by_cases h : q.1 < k
    · simp [h]
    · have hqk : q = ⟨k, hk⟩ := Fin.ext (show q.1 = k by omega)
      subst hqk
      simp
  right_inv := fun ⟨u, x⟩ ↦ Prod.ext
    (funext fun ⟨q, hq⟩ ↦ by simp [hq])
    (by simp)

/-- Forward application of `prefixStepEquiv`. -/
@[simp, grind =] theorem prefixStepEquiv_apply (k : ℕ) (hk : k < d)
    (u : PrefixIdx d n (k + 1)) :
    prefixStepEquiv (n := n) k hk u =
      (fun q : {q : Fin d // q.1 < k} ↦ u ⟨q.1, Nat.lt_succ_of_lt q.2⟩,
        u ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩) := by rfl

/-- Evaluating `(prefixStepEquiv k hk).symm (u, x)` at a coordinate `< k`. -/
@[simp, grind =] theorem prefixStepEquiv_symm_of_lt (k : ℕ) (hk : k < d)
    (u : PrefixIdx d n k) (x : Fin (n ⟨k, hk⟩)) (q : Fin d) (hq : q.1 < k) :
    (prefixStepEquiv (n := n) k hk).symm (u, x) ⟨q, Nat.lt_succ_of_lt hq⟩ = u ⟨q, hq⟩ :=
  dite_eq_left hq

/-- Evaluating `(prefixStepEquiv k hk).symm (u, x)` at coordinate `k`. -/
@[simp, grind =] theorem prefixStepEquiv_symm_self (k : ℕ) (hk : k < d)
    (u : PrefixIdx d n k) (x : Fin (n ⟨k, hk⟩)) :
    (prefixStepEquiv (n := n) k hk).symm (u, x) ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩ = x := by
  simp [prefixStepEquiv]

/-- Canonical equivalence splitting a `k`-suffix multi-index into the `k`-th mode index and a
`(k + 1)`-suffix multi-index, for `k < d`. -/
def suffixStepEquiv (k : ℕ) (hk : k < d) :
    SuffixIdx d n k ≃ Fin (n ⟨k, hk⟩) × SuffixIdx d n (k + 1) where
  toFun v := (v ⟨⟨k, hk⟩, le_rfl⟩, fun q ↦ v ⟨q.1, Nat.le_of_succ_le q.2⟩)
  invFun xv q :=
    if h : k + 1 ≤ q.1.1 then xv.2 ⟨q.1, h⟩
    else Fin.cast (congr_arg n (Fin.ext (show k = q.1.1 by have := q.2; omega))) xv.1
  left_inv v := funext fun ⟨q, hq⟩ ↦ by
    by_cases h : k + 1 ≤ q.1
    · simp [h]
    · have hqk : q = ⟨k, hk⟩ := Fin.ext (show q.1 = k by omega)
      subst hqk
      simp [h]
  right_inv := fun ⟨x, v⟩ ↦ Prod.ext
    (by simp)
    (funext fun ⟨q, hq⟩ ↦ by simp [hq])

/-- Forward application of `suffixStepEquiv`. -/
@[simp, grind =] theorem suffixStepEquiv_apply (k : ℕ) (hk : k < d)
    (v : SuffixIdx d n k) :
    suffixStepEquiv (n := n) k hk v =
      (v ⟨⟨k, hk⟩, le_rfl⟩,
        fun q : {q : Fin d // k + 1 ≤ q.1} ↦ v ⟨q.1, Nat.le_of_succ_le q.2⟩) := by rfl

/-- Evaluating `(suffixStepEquiv k hk).symm (x, v)` at coordinate `k`. -/
@[simp, grind =] theorem suffixStepEquiv_symm_self (k : ℕ) (hk : k < d)
    (x : Fin (n ⟨k, hk⟩)) (v : SuffixIdx d n (k + 1)) :
    (suffixStepEquiv (n := n) k hk).symm (x, v) ⟨⟨k, hk⟩, le_rfl⟩ = x := by
  simp [suffixStepEquiv]

/-- Evaluating `(suffixStepEquiv k hk).symm (x, v)` at a coordinate `≥ k + 1`. -/
@[simp, grind =] theorem suffixStepEquiv_symm_of_ge (k : ℕ) (hk : k < d)
    (x : Fin (n ⟨k, hk⟩)) (v : SuffixIdx d n (k + 1)) (q : Fin d) (hq : k + 1 ≤ q.1) :
    (suffixStepEquiv (n := n) k hk).symm (x, v) ⟨q, Nat.le_of_succ_le hq⟩ = v ⟨q, hq⟩ :=
  dite_eq_left hq

/-- Shifting mode `k` from suffix to prefix leaves `spliceIdx` invariant. -/
@[simp, grind =] theorem spliceIdx_prefixStepEquiv_symm (k : ℕ) (hk : k < d)
    (u : PrefixIdx d n k) (x : Fin (n ⟨k, hk⟩)) (v : SuffixIdx d n (k + 1)) :
    spliceIdx (k + 1) ((prefixStepEquiv (n := n) k hk).symm (u, x)) v =
      spliceIdx k u ((suffixStepEquiv (n := n) k hk).symm (x, v)) := by
  funext q
  by_cases hlt : q.1 < k
  · rw [spliceIdx_of_lt _ _ (Nat.lt_succ_of_lt hlt), spliceIdx_of_lt _ _ hlt,
      prefixStepEquiv_symm_of_lt k hk u x q hlt]
  · by_cases heq : q.1 = k
    · have hqk : q = ⟨k, hk⟩ := Fin.ext heq
      subst hqk
      rw [spliceIdx_of_lt (k := k + 1) _ _ (Nat.lt_succ_self k),
        spliceIdx_of_ge (k := k) _ _ le_rfl,
        prefixStepEquiv_symm_self, suffixStepEquiv_symm_self]
    · have hge : k + 1 ≤ q.1 := by omega
      rw [spliceIdx_of_ge (k := k + 1) _ _ hge,
        spliceIdx_of_ge (k := k) _ _ (Nat.le_of_succ_le hge),
        suffixStepEquiv_symm_of_ge k hk x v q hge]

/-- Unfolding shift identity: shifting mode `k` between row and column indices of
`prefixUnfolding`. -/
@[grind =] theorem prefixUnfolding_prefixStepEquiv_symm {R : Type*}
    (f : ((q : Fin d) → Fin (n q)) → R) (k : ℕ) (hk : k < d)
    (u : PrefixIdx d n k) (x : Fin (n ⟨k, hk⟩)) (v : SuffixIdx d n (k + 1)) :
    prefixUnfolding f (k + 1) ((prefixStepEquiv (n := n) k hk).symm (u, x)) v =
      prefixUnfolding f k u ((suffixStepEquiv (n := n) k hk).symm (x, v)) := by
  simp only [prefixUnfolding_apply, spliceIdx_prefixStepEquiv_symm]

/-- Canonical equivalence identifying `PrefixIdx d n 1` with `Fin (n ⟨0, hd⟩)` for `0 < d`. -/
def prefixIdxOneEquiv (hd : 0 < d) : PrefixIdx d n 1 ≃ Fin (n ⟨0, hd⟩) where
  toFun u := u ⟨⟨0, hd⟩, Nat.zero_lt_one⟩
  invFun x q := Fin.cast (congr_arg n (Fin.ext (show 0 = q.1.1 by have := q.2; omega))) x
  left_inv u := funext fun ⟨q, hq⟩ ↦ by
    have hq0 : q = ⟨0, hd⟩ := Fin.ext (show q.1 = 0 by omega)
    subst hq0
    rfl
  right_inv _ := rfl

/-- Forward application of `prefixIdxOneEquiv`. -/
@[simp, grind =] theorem prefixIdxOneEquiv_apply (hd : 0 < d) (u : PrefixIdx d n 1) :
    prefixIdxOneEquiv (n := n) hd u = u ⟨⟨0, hd⟩, Nat.zero_lt_one⟩ := by rfl

/-- Evaluating `(prefixIdxOneEquiv hd).symm x` at mode `0`. -/
@[simp, grind =] theorem prefixIdxOneEquiv_symm_apply (hd : 0 < d) (x : Fin (n ⟨0, hd⟩)) :
    (prefixIdxOneEquiv (n := n) hd).symm x ⟨⟨0, hd⟩, Nat.zero_lt_one⟩ = x := by rfl

/-- Canonical equivalence identifying `SuffixIdx d n (d - 1)` with `Fin (n ⟨d - 1, _⟩)` for
`0 < d`. -/
def suffixIdxLastEquiv (hd : 0 < d) :
    SuffixIdx d n (d - 1) ≃ Fin (n ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩) where
  toFun v := v ⟨⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩, le_rfl⟩
  invFun x q :=
    Fin.cast (congr_arg n (Fin.ext (show d - 1 = q.1.1 by have := q.1.2; have := q.2; omega))) x
  left_inv v := funext fun ⟨q, hq⟩ ↦ by
    have hql : q = ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ :=
      Fin.ext (show q.1 = d - 1 by have := q.2; omega)
    subst hql
    rfl
  right_inv _ := rfl

/-- Forward application of `suffixIdxLastEquiv`. -/
@[simp, grind =] theorem suffixIdxLastEquiv_apply (hd : 0 < d) (v : SuffixIdx d n (d - 1)) :
    suffixIdxLastEquiv (n := n) hd v =
      v ⟨⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩, le_rfl⟩ := by rfl

/-- Evaluating `(suffixIdxLastEquiv hd).symm x` at mode `d - 1`. -/
@[simp, grind =] theorem suffixIdxLastEquiv_symm_apply (hd : 0 < d)
    (x : Fin (n ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩)) :
    (suffixIdxLastEquiv (n := n) hd).symm x
      ⟨⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩, le_rfl⟩ = x := by rfl

end IndexAlgebra

/-! ### 2. Low-rank unfolding factorization from a tensor-train representation -/

section UnfoldingFactor

variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R]

private lemma suffix_ind {m : ℕ} (P : (k : ℕ) → k ≤ m → Prop) (hm : P m le_rfl)
    (hstep : ∀ k (hk : k < m), P (k + 1) hk → P k hk.le) (k : ℕ) (hk : k ≤ m) : P k hk := by
  generalize hdiff : m - k = s
  induction s generalizing k with
  | zero =>
    have hkm : k = m := by omega
    subst hkm
    exact hm
  | succ s ih =>
    have hlt : k < m := by omega
    exact hstep k hlt (ih (k + 1) hlt (by omega))

/-- Left (prefix) unfolding factor `Φ_k` of a TT decomposition `T`, obtained by contracting
cores `0, ..., k - 1` along a prefix multi-index `u : PrefixIdx d n k`. -/
def prefixUnfoldingFactor [NeZero (r 0)] (T : TTDecomposition d n r R) :
    (k : ℕ) → (hk : k ≤ d) →
      Matrix (PrefixIdx d n k) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) R
  | 0, _ => Matrix.of fun _ α ↦
      if α = ⟨0, NeZero.pos (r 0)⟩ then 1 else 0
  | k + 1, hk => Matrix.of fun u α ↦
      ∑ γ : Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
        prefixUnfoldingFactor T k (Nat.le_of_succ_le hk)
            (prefixStepEquiv (n := n) k hk u).1 γ *
          T.cores ⟨k, hk⟩ γ (prefixStepEquiv (n := n) k hk u).2 α

/-- Base case `k = 0` of `prefixUnfoldingFactor`. -/
@[simp, grind =] theorem prefixUnfoldingFactor_zero [NeZero (r 0)] (T : TTDecomposition d n r R)
    (h0 : 0 ≤ d) (u : PrefixIdx d n 0) (α : Fin (r ⟨0, Nat.zero_lt_succ d⟩)) :
    prefixUnfoldingFactor T 0 h0 u α = if α = ⟨0, NeZero.pos (r 0)⟩ then 1 else 0 := by rfl

/-- Step recurrence for `prefixUnfoldingFactor` at `k + 1`. -/
@[simp, grind =] theorem prefixUnfoldingFactor_succ [NeZero (r 0)] (T : TTDecomposition d n r R)
    (k : ℕ) (hk : k < d) (u : PrefixIdx d n k) (x : Fin (n ⟨k, hk⟩))
    (α : Fin (r ⟨k + 1, Nat.succ_lt_succ hk⟩)) :
    prefixUnfoldingFactor T (k + 1) hk ((prefixStepEquiv (n := n) k hk).symm (u, x)) α =
      ∑ γ : Fin (r ⟨k, Nat.lt_succ_of_le hk.le⟩),
        prefixUnfoldingFactor T k hk.le u γ * T.cores ⟨k, hk⟩ γ x α := by
  simp only [prefixUnfoldingFactor, Matrix.of_apply, Equiv.apply_symm_apply]

/-- Value of `prefixUnfoldingFactor` at `k = 1` for `0 < d`. -/
@[simp, grind =] theorem prefixUnfoldingFactor_one [NeZero (r 0)] (T : TTDecomposition d n r R)
    (hd : 0 < d) (x : Fin (n ⟨0, hd⟩)) (α : Fin (r ⟨1, Nat.succ_lt_succ hd⟩)) :
    prefixUnfoldingFactor T 1 hd ((prefixIdxOneEquiv (n := n) hd).symm x) α =
      T.cores ⟨0, hd⟩ ⟨0, NeZero.pos (r 0)⟩ x α := by
  have h1 : (prefixIdxOneEquiv (n := n) hd).symm x =
      (prefixStepEquiv (n := n) 0 hd).symm (fun q ↦ absurd q.2 (Nat.not_lt_zero _), x) := by
    funext ⟨q, hq⟩
    have hq0 : q = ⟨0, hd⟩ := Fin.ext (show q.1 = 0 by omega)
    subst hq0
    simp
  rw [h1, prefixUnfoldingFactor_succ]
  simp only [prefixUnfoldingFactor_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Compatibility between `prefixUnfoldingFactor` and `TTDecomposition.prefixMat` on any full
multi-index extending `u`. -/
theorem prefixUnfoldingFactor_eq_prefixMat [NeZero (r 0)] (T : TTDecomposition d n r R)
    (k : ℕ) (hk : k ≤ d) (u : PrefixIdx d n k) (v : SuffixIdx d n k)
    (α : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) :
    prefixUnfoldingFactor T k hk u α =
      T.prefixMat k hk (spliceIdx k u v) ⟨0, NeZero.pos (r 0)⟩ α := by
  induction k with
  | zero =>
    simp only [prefixUnfoldingFactor_zero, TTDecomposition.prefixMat_zero, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  | succ k ih =>
    obtain ⟨⟨u', x⟩, hu⟩ := (prefixStepEquiv (n := n) k hk).symm.surjective u
    rw [← hu, prefixUnfoldingFactor_succ, spliceIdx_prefixStepEquiv_symm,
      TTDecomposition.prefixMat_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [ih (Nat.le_of_succ_le hk) u' ((suffixStepEquiv (n := n) k hk).symm (x, v)) γ,
      TTDecomposition.slice_apply, spliceIdx_of_ge (k := k) _ _ le_rfl, suffixStepEquiv_symm_self]

/-- Right (suffix) unfolding factor `Ψ_k` of a TT decomposition `T`, obtained by contracting
cores `k, ..., d - 1` along a suffix multi-index `v : SuffixIdx d n k`. -/
def suffixUnfoldingFactor [NeZero (r (Fin.last d))] (T : TTDecomposition d n r R)
    (k : ℕ) (hk : k ≤ d) :
    Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) (SuffixIdx d n k) R :=
  if hlt : k < d then
    Matrix.of fun α v ↦
      ∑ γ : Fin (r ⟨k + 1, Nat.succ_lt_succ hlt⟩),
        T.cores ⟨k, hlt⟩ α (suffixStepEquiv (n := n) k hlt v).1 γ *
          suffixUnfoldingFactor T (k + 1) hlt γ (suffixStepEquiv (n := n) k hlt v).2
  else
    Matrix.of fun α _ ↦
      if α.1 = 0 then 1 else 0
termination_by d - k
decreasing_by omega

/-- Base case `k = d` of `suffixUnfoldingFactor`. -/
@[simp, grind =] theorem suffixUnfoldingFactor_last [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (v : SuffixIdx d n d)
    (α : Fin (r ⟨d, Nat.lt_succ_self d⟩)) :
    suffixUnfoldingFactor T d le_rfl α v = if α.1 = 0 then 1 else 0 := by
  rw [suffixUnfoldingFactor]
  simp

/-- Step recurrence for `suffixUnfoldingFactor` when `k < d`. -/
@[simp, grind =] theorem suffixUnfoldingFactor_of_lt [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (k : ℕ) (hk : k < d) (α : Fin (r ⟨k, Nat.lt_succ_of_le hk.le⟩))
    (x : Fin (n ⟨k, hk⟩)) (v : SuffixIdx d n (k + 1)) :
    suffixUnfoldingFactor T k hk.le α ((suffixStepEquiv (n := n) k hk).symm (x, v)) =
      ∑ γ : Fin (r ⟨k + 1, Nat.succ_lt_succ hk⟩),
        T.cores ⟨k, hk⟩ α x γ * suffixUnfoldingFactor T (k + 1) hk γ v := by
  rw [suffixUnfoldingFactor]
  simp only [hk, ↓reduceDIte, Matrix.of_apply, Equiv.apply_symm_apply]

/-- Compatibility between `suffixUnfoldingFactor` and `TTDecomposition.suffixMat` on any full
multi-index extending `v`. -/
theorem suffixUnfoldingFactor_eq_suffixMat [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d) (u : PrefixIdx d n k)
    (v : SuffixIdx d n k) (α : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) :
    suffixUnfoldingFactor T k hk α v =
      T.suffixMat k hk (spliceIdx k u v) α ⟨0, NeZero.pos (r (Fin.last d))⟩ := by
  refine suffix_ind
    (fun k hk ↦ ∀ (u : PrefixIdx d n k) (v : SuffixIdx d n k)
      (α : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)),
      suffixUnfoldingFactor T k hk α v =
        T.suffixMat k hk (spliceIdx k u v) α ⟨0, NeZero.pos (r (Fin.last d))⟩)
    (fun u v α ↦ by
      simp only [suffixUnfoldingFactor_last, TTDecomposition.suffixMat_last, Matrix.one_apply,
        Fin.ext_iff])
    (fun k hlt ih u v α ↦ ?_) k hk u v α
  obtain ⟨⟨x, v'⟩, hv⟩ := (suffixStepEquiv (n := n) k hlt).symm.surjective v
  rw [← hv, suffixUnfoldingFactor_of_lt, ← spliceIdx_prefixStepEquiv_symm,
    TTDecomposition.suffixMat_eq_slice_mul _ k hlt, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [ih ((prefixStepEquiv (n := n) k hlt).symm (u, x)) v' γ,
    TTDecomposition.slice_apply, spliceIdx_of_lt (k := k + 1) _ _ (Nat.lt_succ_self k),
    prefixStepEquiv_symm_self]

/-- Low-rank unfolding factorization of `T.eval`: the `k`-th prefix unfolding equals the product
of the `k`-th prefix and suffix unfolding factors (`prefixUnfolding T.eval k = Φ_k * Ψ_k`). -/
theorem prefixUnfolding_eval_eq_mul [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d) :
    prefixUnfolding T.eval k =
      prefixUnfoldingFactor T k hk * suffixUnfoldingFactor T k hk := by
  ext u v
  rw [prefixUnfolding_apply, T.eval_eq_prefixMat_mul_suffixMat k hk, Matrix.mul_apply,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [prefixUnfoldingFactor_eq_prefixMat T k hk u v γ,
    suffixUnfoldingFactor_eq_suffixMat T k hk u v γ]

/-- Evaluation at the last mode via the `(d - 1)`-th prefix unfolding factor and last core,
for `0 < d`. -/
theorem prefixUnfolding_eval_last [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (hd : 0 < d) (u : PrefixIdx d n (d - 1))
    (x : Fin (n ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩)) :
    prefixUnfolding T.eval (d - 1) u ((suffixIdxLastEquiv (n := n) hd).symm x) =
      ∑ γ : Fin (r ⟨d - 1, Nat.lt_succ_of_le (Nat.sub_le d 1)⟩),
        prefixUnfoldingFactor T (d - 1) (Nat.sub_le d 1) u γ *
          T.cores ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ γ x
            ⟨0, by
              have hlast : (⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ : Fin d).succ = Fin.last d :=
                Fin.ext (show d - 1 + 1 = d by omega)
              rw [hlast]; exact NeZero.pos (r (Fin.last d))⟩ := by
  have hd1 : d - 1 < d := Nat.sub_lt hd Nat.zero_lt_one
  have hcast : d - 1 + 1 = d := Nat.sub_add_cancel hd
  have h1 : (suffixIdxLastEquiv (n := n) hd).symm x =
      (suffixStepEquiv (n := n) (d - 1) hd1).symm
        (x, fun q ↦ absurd q.2 (by have := q.1.2; omega)) := by
    funext ⟨q, hq⟩
    have hql : q = ⟨d - 1, hd1⟩ := Fin.ext (show q.1 = d - 1 by have := q.2; omega)
    subst hql
    simp
  rw [prefixUnfolding_eval_eq_mul T (d - 1) (Nat.sub_le d 1), Matrix.mul_apply, h1]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [suffixUnfoldingFactor_of_lt]
  congr 1
  have hlast_eq : ∀ (m : ℕ) (hm : m = d) (v : SuffixIdx d n m)
      (β : Fin (r ⟨m, Nat.lt_succ_of_le hm.le⟩)),
      suffixUnfoldingFactor T m hm.le β v = if β.1 = 0 then 1 else 0 := by
    rintro _ rfl v β; exact suffixUnfoldingFactor_last T v β
  have hzero : 0 < r (⟨d - 1, hd1⟩ : Fin d).succ := by
    have hlast : (⟨d - 1, hd1⟩ : Fin d).succ = Fin.last d := Fin.ext hcast
    rw [hlast]; exact NeZero.pos (r (Fin.last d))
  calc ∑ β : Fin (r ⟨d - 1 + 1, Nat.succ_lt_succ hd1⟩),
        T.cores ⟨d - 1, hd1⟩ γ x β *
          suffixUnfoldingFactor T (d - 1 + 1) hd1 β
            (fun q ↦ absurd q.2 (by have := q.1.2; omega))
      = ∑ β : Fin (r ⟨d - 1 + 1, Nat.succ_lt_succ hd1⟩),
          T.cores ⟨d - 1, hd1⟩ γ x β * (if β = ⟨0, hzero⟩ then 1 else 0) := by
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [hlast_eq (d - 1 + 1) hcast]
            simp only [Fin.ext_iff]
    _ = T.cores ⟨d - 1, hd1⟩ γ x ⟨0, hzero⟩ := by
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end UnfoldingFactor

/-! ### 3. Core Determining Equations (CDEs) -/

section CoreDeterminingEquations

variable {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]

/-- The Core Determining Equations (CDEs) for a TT decomposition `G` of a tensor `f` with target
bond ranks `r` (satisfying `r 0 = 1`, `r (Fin.last d) = 1`) and interior column-space factor
matrices `Φ k : Matrix (PrefixIdx d n k) (Fin (r ⟨k, _⟩)) K` (`0 < k < d`), for `2 ≤ d`. -/
def SatisfiesCDE (hd : 2 ≤ d) (f : ((q : Fin d) → Fin (n q)) → K)
    (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (Φ : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Matrix (PrefixIdx d n k) (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) K)
    (G : TTDecomposition d n r K) : Prop :=
  (∀ (x : Fin (n ⟨0, by omega⟩)) (α : Fin (r ⟨1, by omega⟩)),
    G.cores ⟨0, by omega⟩ ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ x α =
      Φ 1 Nat.zero_lt_one (by omega) ((prefixIdxOneEquiv (n := n) (by omega)).symm x) α) ∧
  (∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < d)
    (x : Fin (n ⟨k, by omega⟩)) (α : Fin (r ⟨k + 1, by omega⟩)),
    (Φ k hk0 (by omega)).mulVec (fun γ ↦ G.cores ⟨k, by omega⟩ γ x α) =
      fun u ↦ Φ (k + 1) (Nat.succ_pos k) hk1
        ((prefixStepEquiv (n := n) k (by omega)).symm (u, x)) α) ∧
  (∀ (x : Fin (n ⟨d - 1, by omega⟩)),
    (Φ (d - 1) (by omega) (by omega)).mulVec
      (fun γ ↦ G.cores ⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ γ x
        ⟨0, by
          have hlast : (⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin d).succ =
              Fin.last d := Fin.ext (show d - 1 + 1 = d by omega)
          rw [hlast, hrd]; exact Nat.zero_lt_one⟩) =
      fun u ↦ prefixUnfolding f (d - 1) u ((suffixIdxLastEquiv (n := n) (by omega)).symm x))

/-- Definitional expansion of `SatisfiesCDE`. -/
theorem satisfiesCDE_def (hd : 2 ≤ d) (f : ((q : Fin d) → Fin (n q)) → K)
    (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (Φ : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Matrix (PrefixIdx d n k) (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) K)
    (G : TTDecomposition d n r K) :
    SatisfiesCDE hd f r hr0 hrd Φ G ↔
      (∀ (x : Fin (n ⟨0, by omega⟩)) (α : Fin (r ⟨1, by omega⟩)),
        G.cores ⟨0, by omega⟩ ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ x α =
          Φ 1 Nat.zero_lt_one (by omega) ((prefixIdxOneEquiv (n := n) (by omega)).symm x) α) ∧
      (∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < d)
        (x : Fin (n ⟨k, by omega⟩)) (α : Fin (r ⟨k + 1, by omega⟩)),
        (Φ k hk0 (by omega)).mulVec (fun γ ↦ G.cores ⟨k, by omega⟩ γ x α) =
          fun u ↦ Φ (k + 1) (Nat.succ_pos k) hk1
            ((prefixStepEquiv (n := n) k (by omega)).symm (u, x)) α) ∧
      (∀ (x : Fin (n ⟨d - 1, by omega⟩)),
        (Φ (d - 1) (by omega) (by omega)).mulVec
          (fun γ ↦ G.cores ⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ γ x
            ⟨0, by
              have hlast : (⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin d).succ =
                  Fin.last d := Fin.ext (show d - 1 + 1 = d by omega)
              rw [hlast, hrd]; exact Nat.zero_lt_one⟩) =
          fun u ↦ prefixUnfolding f (d - 1) u ((suffixIdxLastEquiv (n := n) (by omega)).symm x)) :=
  Iff.rfl

/-- Characterization of `SatisfiesCDE`. -/
@[simp, grind =] theorem satisfiesCDE_iff (hd : 2 ≤ d) (f : ((q : Fin d) → Fin (n q)) → K)
    (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (Φ : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Matrix (PrefixIdx d n k) (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) K)
    (G : TTDecomposition d n r K) :
    SatisfiesCDE hd f r hr0 hrd Φ G ↔
      (∀ (x : Fin (n ⟨0, by omega⟩)) (α : Fin (r ⟨1, by omega⟩)),
        G.cores ⟨0, by omega⟩ ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ x α =
          Φ 1 Nat.zero_lt_one (by omega) ((prefixIdxOneEquiv (n := n) (by omega)).symm x) α) ∧
      (∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < d)
        (x : Fin (n ⟨k, by omega⟩)) (α : Fin (r ⟨k + 1, by omega⟩)),
        (Φ k hk0 (by omega)).mulVec (fun γ ↦ G.cores ⟨k, by omega⟩ γ x α) =
          fun u ↦ Φ (k + 1) (Nat.succ_pos k) hk1
            ((prefixStepEquiv (n := n) k (by omega)).symm (u, x)) α) ∧
      (∀ (x : Fin (n ⟨d - 1, by omega⟩)),
        (Φ (d - 1) (by omega) (by omega)).mulVec
          (fun γ ↦ G.cores ⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ γ x
            ⟨0, by
              have hlast : (⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin d).succ =
                  Fin.last d := Fin.ext (show d - 1 + 1 = d by omega)
              rw [hlast, hrd]; exact Nat.zero_lt_one⟩) =
          fun u ↦ prefixUnfolding f (d - 1) u ((suffixIdxLastEquiv (n := n) (by omega)).symm x)) :=
  Iff.rfl

/-- Any solution `G` of the CDEs reproduces every interior prefix unfolding factor `Φ k`
(`0 < k < d`). -/
theorem prefixUnfoldingFactor_eq_of_satisfiesCDE {hd : 2 ≤ d}
    {f : ((q : Fin d) → Fin (n q)) → K} {r : Fin (d + 1) → ℕ}
    {hr0 : r 0 = 1} {hrd : r (Fin.last d) = 1} [NeZero (r 0)]
    {Φ : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Matrix (PrefixIdx d n k) (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) K}
    {G : TTDecomposition d n r K} (hG : SatisfiesCDE hd f r hr0 hrd Φ G)
    (k : ℕ) (hk0 : 0 < k) (hkd : k < d) :
    prefixUnfoldingFactor G k hkd.le = Φ k hk0 hkd := by
  induction k with
  | zero => exact absurd hk0 (Nat.lt_irrefl 0)
  | succ k ih =>
    by_cases hkzero : k = 0
    · subst hkzero
      ext u α
      obtain ⟨x, hx⟩ := (prefixIdxOneEquiv (n := n) (by omega)).symm.surjective u
      rw [← hx, prefixUnfoldingFactor_one G (by omega) x α]
      exact hG.1 x α
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hkzero
      have hprev : prefixUnfoldingFactor G k (by omega) = Φ k hkpos (by omega) :=
        ih hkpos (by omega)
      ext u α
      obtain ⟨⟨u', x⟩, hu⟩ := (prefixStepEquiv (n := n) k (by omega)).symm.surjective u
      rw [← hu, prefixUnfoldingFactor_succ G k (by omega) u' x α, hprev]
      have hmid := congr_fun (hG.2.1 k hkpos hkd x α) u'
      simpa [Matrix.mulVec, dotProduct] using hmid

/-- **Unconditional exact reconstruction from CDEs**: every TT decomposition `G` solving the CDEs
evaluates to `f` exactly, with no column-rank or range assumptions on `Φ`. -/
theorem eval_eq_of_satisfiesCDE {hd : 2 ≤ d}
    {f : ((q : Fin d) → Fin (n q)) → K} {r : Fin (d + 1) → ℕ}
    {hr0 : r 0 = 1} {hrd : r (Fin.last d) = 1}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    {Φ : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Matrix (PrefixIdx d n k) (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) K}
    {G : TTDecomposition d n r K} (hG : SatisfiesCDE hd f r hr0 hrd Φ G) :
    G.eval = f := by
  have hd0 : 0 < d := by omega
  funext i
  obtain ⟨u, v, huv⟩ :
      ∃ (u : PrefixIdx d n (d - 1)) (v : SuffixIdx d n (d - 1)), spliceIdx (d - 1) u v = i :=
    ⟨(spliceIdxEquiv d n (d - 1)).symm i |>.1, (spliceIdxEquiv d n (d - 1)).symm i |>.2,
      (spliceIdxEquiv d n (d - 1)).apply_symm_apply i⟩
  obtain ⟨x, hx⟩ := (suffixIdxLastEquiv (n := n) hd0).symm.surjective v
  rw [← huv, ← hx, ← prefixUnfolding_apply G.eval (d - 1),
    prefixUnfolding_eval_last G hd0 u x,
    prefixUnfoldingFactor_eq_of_satisfiesCDE hG (d - 1) (by omega) (by omega)]
  have hlast := congr_fun (hG.2.2 x) u
  simpa [Matrix.mulVec, dotProduct, prefixUnfolding_apply] using hlast

/-- Helper: every column of `prefixUnfolding f (k + 1)` restricted to a fixed mode index `x` at
mode `k` lies in the column space of `prefixUnfolding f k`. -/
private lemma col_prefixStep_mem_range_prefixUnfolding
    (f : ((q : Fin d) → Fin (n q)) → K) (k : ℕ) (hk : k < d)
    (x : Fin (n ⟨k, hk⟩)) (w : PrefixIdx d n (k + 1) → K)
    (hw : w ∈ LinearMap.range (prefixUnfolding f (k + 1)).mulVecLin) :
    (fun u : PrefixIdx d n k ↦ w ((prefixStepEquiv (n := n) k hk).symm (u, x))) ∈
      LinearMap.range (prefixUnfolding f k).mulVecLin := by
  classical
  obtain ⟨c, rfl⟩ := hw
  refine ⟨fun v : SuffixIdx d n k ↦
      if v ⟨⟨k, hk⟩, le_rfl⟩ = x then c (suffixStepEquiv (n := n) k hk v).2 else 0, ?_⟩
  funext u
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  rw [← (suffixStepEquiv (n := n) k hk).symm.sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ x' : Fin (n ⟨k, hk⟩),
      (∑ v' : SuffixIdx d n (k + 1),
        prefixUnfolding f k u ((suffixStepEquiv (n := n) k hk).symm (x', v')) *
          (if (suffixStepEquiv (n := n) k hk).symm (x', v') ⟨⟨k, hk⟩, le_rfl⟩ = x
            then c (suffixStepEquiv (n := n) k hk ((suffixStepEquiv (n := n) k hk).symm (x', v'))).2
            else 0)) =
      if x' = x then
        ∑ v' : SuffixIdx d n (k + 1),
          prefixUnfolding f (k + 1) ((prefixStepEquiv (n := n) k hk).symm (u, x)) v' * c v'
      else 0 := by
    intro x'
    by_cases hxx : x' = x
    · subst hxx
      simp only [↓reduceIte, suffixStepEquiv_symm_self, Equiv.apply_symm_apply,
        prefixUnfolding_prefixStepEquiv_symm]
    · simp only [hxx, ↓reduceIte, suffixStepEquiv_symm_self, mul_zero, Finset.sum_const_zero]
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Unconditional existence of CDE solutions**: if every interior factor matrix `Φ k`
(`0 < k < d`) has the same column space as `prefixUnfolding f k`, then there exists a TT
decomposition `G` solving the CDEs (and hence satisfying `G.eval = f`). -/
theorem exists_satisfiesCDE {hd : 2 ≤ d} (f : ((q : Fin d) → Fin (n q)) → K)
    (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (Φ : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Matrix (PrefixIdx d n k) (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) K)
    (hrange : ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < d),
      LinearMap.range (Φ k hk0 hkd).mulVecLin =
        LinearMap.range (prefixUnfolding f k).mulVecLin) :
    ∃ G : TTDecomposition d n r K, SatisfiesCDE hd f r hr0 hrd Φ G := by
  classical
  have hmid_ex : ∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < d)
      (x : Fin (n ⟨k, by omega⟩)) (α : Fin (r ⟨k + 1, by omega⟩)),
      ∃ g : Fin (r ⟨k, by omega⟩) → K,
        (Φ k hk0 (by omega)).mulVec g =
          fun u ↦ Φ (k + 1) (Nat.succ_pos k) hk1
            ((prefixStepEquiv (n := n) k (by omega)).symm (u, x)) α := by
    intro k hk0 hk1 x α
    have hcol : (fun u' ↦ Φ (k + 1) (Nat.succ_pos k) hk1 u' α) ∈
        LinearMap.range (prefixUnfolding f (k + 1)).mulVecLin := by
      rw [← hrange (k + 1) (Nat.succ_pos k) hk1]
      refine ⟨Pi.single α 1, ?_⟩
      funext u'
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hmem : (fun u ↦ Φ (k + 1) (Nat.succ_pos k) hk1
        ((prefixStepEquiv (n := n) k (by omega)).symm (u, x)) α) ∈
        LinearMap.range (Φ k hk0 (by omega)).mulVecLin := by
      rw [hrange k hk0 (by omega)]
      exact col_prefixStep_mem_range_prefixUnfolding f k (by omega) x _ hcol
    obtain ⟨g, hg⟩ := hmem
    exact ⟨g, hg⟩
  have hlast_ex : ∀ (x : Fin (n ⟨d - 1, by omega⟩)),
      ∃ g : Fin (r ⟨d - 1, by omega⟩) → K,
        (Φ (d - 1) (by omega) (by omega)).mulVec g =
          fun u ↦ prefixUnfolding f (d - 1) u
            ((suffixIdxLastEquiv (n := n) (by omega)).symm x) := by
    intro x
    have hmem : (fun u ↦ prefixUnfolding f (d - 1) u
        ((suffixIdxLastEquiv (n := n) (by omega)).symm x)) ∈
        LinearMap.range (Φ (d - 1) (by omega) (by omega)).mulVecLin := by
      rw [hrange (d - 1) (by omega) (by omega)]
      refine ⟨Pi.single ((suffixIdxLastEquiv (n := n) (by omega)).symm x) 1, ?_⟩
      funext u
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    obtain ⟨g, hg⟩ := hmem
    exact ⟨g, hg⟩
  let G : TTDecomposition d n r K :=
    { cores := fun p γ x α ↦
        if hp0 : p.1 = 0 then
          Φ 1 Nat.zero_lt_one (by omega)
            ((prefixIdxOneEquiv (n := n) (by omega)).symm
              (Fin.cast (congr_arg n (Fin.ext hp0)) x))
            (Fin.cast (congr_arg r (Fin.ext (show p.1 + 1 = 1 by omega))) α)
        else if hpl : p.1 + 1 < d then
          (hmid_ex p.1 (Nat.pos_of_ne_zero hp0) hpl x α).choose γ
        else
          (hlast_ex (Fin.cast (congr_arg n
            (Fin.ext (show p.1 = d - 1 by have := p.2; omega))) x)).choose
            (Fin.cast (congr_arg r
              (Fin.ext (show p.1 = d - 1 by have := p.2; omega))) γ) }
  refine ⟨G, ?_, ?_, ?_⟩
  · intro x α
    simp only [G, ↓reduceDIte, Fin.cast_refl, id_eq]
  · intro k hk0 hk1 x α
    have hk0' : k ≠ 0 := Nat.ne_of_gt hk0
    have hfun : (fun γ ↦ G.cores ⟨k, by omega⟩ γ x α) =
        (hmid_ex k hk0 hk1 x α).choose := by
      funext γ
      simp only [G, hk0', ↓reduceDIte, hk1]
    rw [hfun]
    exact (hmid_ex k hk0 hk1 x α).choose_spec
  · intro x
    have hne0 : d - 1 ≠ 0 := by omega
    have hnotlt : ¬ (d - 1 + 1 < d) := by omega
    have hfun : (fun γ ↦ G.cores ⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ γ x
        ⟨0, by
          have hlast : (⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin d).succ =
              Fin.last d := Fin.ext (show d - 1 + 1 = d by omega)
          rw [hlast, hrd]; exact Nat.zero_lt_one⟩) =
        (hlast_ex x).choose := by
      funext γ
      simp only [G, hne0, ↓reduceDIte, hnotlt, Fin.cast_refl, id_eq]
    rw [hfun]
    exact (hlast_ex x).choose_spec

/-- **Sharp uniqueness of CDE solutions**: if every interior factor matrix `Φ k` (`0 < k < d`)
has the same column space as `prefixUnfolding f k` and has injective `mulVec` (full column rank),
then there exists a unique TT decomposition `G` solving the CDEs. -/
theorem existsUnique_satisfiesCDE_of_mulVec_injective {hd : 2 ≤ d}
    (f : ((q : Fin d) → Fin (n q)) → K)
    (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (Φ : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Matrix (PrefixIdx d n k) (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) K)
    (hrange : ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < d),
      LinearMap.range (Φ k hk0 hkd).mulVecLin =
        LinearMap.range (prefixUnfolding f k).mulVecLin)
    (hinj : ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < d),
      Function.Injective (Φ k hk0 hkd).mulVec) :
    ∃! G : TTDecomposition d n r K, SatisfiesCDE hd f r hr0 hrd Φ G := by
  obtain ⟨G, hG⟩ := exists_satisfiesCDE (hd := hd) f r hr0 hrd Φ hrange
  refine ⟨G, hG, fun H hH ↦ ?_⟩
  ext p γ x α
  by_cases hp0 : p.1 = 0
  · rcases p with ⟨pval, hpval⟩
    dsimp only at hp0
    subst hp0
    have hγ : γ = ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ := Fin.ext (by
      have h0 : r (⟨0, hpval⟩ : Fin d).castSucc = 1 := by
        have hc : (⟨0, hpval⟩ : Fin d).castSucc = 0 := Fin.ext rfl
        rw [hc, hr0]
      have h2 : γ.1 < 1 := h0 ▸ γ.2
      change γ.1 = 0
      omega)
    subst hγ
    rw [hH.1 x α, hG.1 x α]
  · have hppos : 0 < p.1 := Nat.pos_of_ne_zero hp0
    by_cases hpl : p.1 + 1 < d
    · have heq : (Φ p.1 hppos p.2).mulVec (fun γ' ↦ H.cores p γ' x α) =
          (Φ p.1 hppos p.2).mulVec (fun γ' ↦ G.cores p γ' x α) := by
        rw [hH.2.1 p.1 hppos hpl x α, hG.2.1 p.1 hppos hpl x α]
      exact congr_fun (hinj p.1 hppos p.2 heq) γ
    · rcases p with ⟨pval, hpval⟩
      dsimp only at hp0 hppos hpl
      have hpval_eq : pval = d - 1 := by omega
      subst hpval_eq
      have hαpos : 0 < r (⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin d).succ := by
        have hlast : (⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin d).succ =
            Fin.last d := Fin.ext (show d - 1 + 1 = d by omega)
        rw [hlast, hrd]; exact Nat.zero_lt_one
      have hα : α = ⟨0, hαpos⟩ := Fin.ext (by
        have hlast : (⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin d).succ = Fin.last d :=
          Fin.ext (show d - 1 + 1 = d by omega)
        have h2 := α.2
        have h3 : r (⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin d).succ = 1 := by
          rw [hlast, hrd]
        change α.1 = 0
        omega)
      subst hα
      have heq : (Φ (d - 1) (by omega) (by omega)).mulVec
            (fun γ' ↦ H.cores ⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ γ' x ⟨0, hαpos⟩) =
          (Φ (d - 1) (by omega) (by omega)).mulVec
            (fun γ' ↦ G.cores ⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ γ' x ⟨0, hαpos⟩) := by
        rw [hH.2.2 x, hG.2.2 x]
      exact congr_fun (hinj (d - 1) (by omega) (by omega) heq) γ

/-- Full column rank criterion: if `Φ` has the same column space as `prefixUnfolding f k` and
the number of columns `r k` equals `(prefixUnfolding f k).rank`, then `Φ.mulVec` is injective. -/
theorem mulVec_injective_of_range_eq_and_rank_eq
    {f : ((q : Fin d) → Fin (n q)) → K} {k m : ℕ}
    {Φ : Matrix (PrefixIdx d n k) (Fin m) K}
    (hrange : LinearMap.range Φ.mulVecLin = LinearMap.range (prefixUnfolding f k).mulVecLin)
    (hrank : (prefixUnfolding f k).rank = m) :
    Function.Injective Φ.mulVec := by
  have hfinrank_range : Module.finrank K (LinearMap.range Φ.mulVecLin) = m := by
    rw [hrange]
    exact hrank
  have hker_add := Φ.mulVecLin.finrank_range_add_finrank_ker
  rw [hfinrank_range, Module.finrank_fin_fun] at hker_add
  have hker_zero : Module.finrank K (LinearMap.ker Φ.mulVecLin) = 0 := by omega
  have hker_bot : LinearMap.ker Φ.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hker_zero
  exact LinearMap.ker_eq_bot.mp hker_bot

/-- **Exact-TT-rank CDE existence, uniqueness, and reconstruction**: if `f` has exact TT rank
profile `r` (`HasTTRank r f`) and each interior factor `Φ k` (`0 < k < d`) spans the column
space of `prefixUnfolding f k`, then there exists a unique TT decomposition `G` solving the
CDEs, and it satisfies `G.eval = f`. -/
theorem existsUnique_satisfiesCDE_of_hasTTRank {hd : 2 ≤ d}
    {f : ((q : Fin d) → Fin (n q)) → K} {r : Fin (d + 1) → ℕ}
    (hTT : HasTTRank r f)
    (Φ : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Matrix (PrefixIdx d n k) (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) K)
    (hrange : ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < d),
      LinearMap.range (Φ k hk0 hkd).mulVecLin =
        LinearMap.range (prefixUnfolding f k).mulVecLin) :
    ∃! G : TTDecomposition d n r K,
      SatisfiesCDE hd f r hTT.1 hTT.2.1 Φ G ∧
        (have : NeZero (r 0) := ⟨by rw [hTT.1]; exact Nat.one_ne_zero⟩
         have : NeZero (r (Fin.last d)) := ⟨by rw [hTT.2.1]; exact Nat.one_ne_zero⟩
         G.eval = f) := by
  have hne0 : NeZero (r 0) := ⟨by rw [hTT.1]; exact Nat.one_ne_zero⟩
  have hned : NeZero (r (Fin.last d)) := ⟨by rw [hTT.2.1]; exact Nat.one_ne_zero⟩
  have hinj : ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < d),
      Function.Injective (Φ k hk0 hkd).mulVec := fun k hk0 hkd ↦
    mulVec_injective_of_range_eq_and_rank_eq (hrange k hk0 hkd)
      (hTT.2.2 ⟨k, Nat.lt_succ_of_le hkd.le⟩)
  obtain ⟨G, hG, huniq⟩ := existsUnique_satisfiesCDE_of_mulVec_injective (hd := hd)
    f r hTT.1 hTT.2.1 Φ hrange hinj
  exact ⟨G, ⟨hG, eval_eq_of_satisfiesCDE hG⟩, fun H hH ↦ huniq H hH.1⟩

end CoreDeterminingEquations

/-! ### 4. Counterexample for rank-deficient CDEs and intended-domain witness -/

section Witnesses

/-- **Non-uniqueness of CDE solutions under non-minimal TT ranks**: for `d = 2`, `n = ![2, 2]`,
`r = ![1, 2, 1]`, and the constant nonzero tensor `f = 1` over `ℝ`, `f` admits a TT representation
with ranks `r`, the all-ones `2 × 2` factor `Φ₁` has the exact same column space as
`prefixUnfolding f 1`, yet two distinct TT decompositions `G₁ ≠ G₂` both satisfy `SatisfiesCDE`
and evaluate to `f`. -/
theorem erratum1_cde_nonunique_fin_two :
    let n : Fin 2 → ℕ := ![2, 2]
    let r : Fin 3 → ℕ := ![1, 2, 1]
    let f : ((q : Fin 2) → Fin (n q)) → ℝ := fun _ ↦ 1
    let Φ : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < 2) →
        Matrix (PrefixIdx 2 n k) (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) ℝ :=
      fun _ _ _ ↦ Matrix.of fun _ _ ↦ 1
    have : NeZero (r 0) := ⟨by decide⟩
    have : NeZero (r (Fin.last 2)) := ⟨by decide⟩
    AdmitsTTWithRanks r f ∧
      (∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < 2),
        LinearMap.range (Φ k hk0 hkd).mulVecLin =
          LinearMap.range (prefixUnfolding f k).mulVecLin) ∧
      ∃ G₁ G₂ : TTDecomposition 2 n r ℝ,
        G₁ ≠ G₂ ∧
        SatisfiesCDE (le_refl 2) f r rfl rfl Φ G₁ ∧
        SatisfiesCDE (le_refl 2) f r rfl rfl Φ G₂ ∧
        G₁.eval = f ∧ G₂.eval = f := by
  intro n r f Φ _ _
  have hrange : ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < 2),
      LinearMap.range (Φ k hk0 hkd).mulVecLin =
        LinearMap.range (prefixUnfolding f k).mulVecLin := by
    intro k hk0 hkd
    have hk1 : k = 1 := by omega
    subst hk1
    ext w
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨c, rfl⟩
      let x0 : Fin (n ⟨1, by decide⟩) := ⟨0, by decide⟩
      refine ⟨fun v ↦ if v = (suffixIdxLastEquiv (n := n) (by decide)).symm x0 then
          ∑ j : Fin (r ⟨1, by decide⟩), c j else 0, ?_⟩
      funext u
      simp only [Matrix.mulVec, dotProduct, prefixUnfolding_apply, Matrix.of_apply, Φ, f,
        one_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rintro ⟨c, rfl⟩
      refine ⟨fun j : Fin (r ⟨1, by decide⟩) ↦ if j.1 = 0 then ∑ v, c v else 0, ?_⟩
      funext u
      simp only [Matrix.mulVec, dotProduct, prefixUnfolding_apply, Matrix.of_apply, Φ, f,
        one_mul]
      have hj0 : (∑ j : Fin (r ⟨1, by decide⟩), if j.1 = 0 then ∑ v, c v else 0) =
          ∑ j : Fin (r ⟨1, by decide⟩), if j = ⟨0, by decide⟩ then ∑ v, c v else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Fin.ext_iff]
      rw [hj0]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let G₁ : TTDecomposition 2 n r ℝ :=
    { cores := fun p γ x α ↦
        if p.1 = 0 then 1
        else if γ.1 = 0 then 1 else 0 }
  let G₂ : TTDecomposition 2 n r ℝ :=
    { cores := fun p γ x α ↦
        if p.1 = 0 then 1
        else if γ.1 = 0 then 0 else 1 }
  have hG₁ : SatisfiesCDE (le_refl 2) f r rfl rfl Φ G₁ := by
    refine ⟨?_, ?_, ?_⟩
    · intro x α; rfl
    · intro k hk0 hk1; omega
    · intro x
      funext u
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, prefixUnfolding_apply, G₁, Φ, f,
        one_mul]
      change (∑ j : Fin (r ⟨1, by decide⟩), if j.1 = 0 then (1 : ℝ) else 0) = 1
      have hj : (∑ j : Fin (r ⟨1, by decide⟩), if j.1 = 0 then (1 : ℝ) else 0) =
          ∑ j : Fin (r ⟨1, by decide⟩), if j = ⟨0, by decide⟩ then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.ext_iff]
      rw [hj]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hG₂ : SatisfiesCDE (le_refl 2) f r rfl rfl Φ G₂ := by
    refine ⟨?_, ?_, ?_⟩
    · intro x α; rfl
    · intro k hk0 hk1; omega
    · intro x
      funext u
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, prefixUnfolding_apply, G₂, Φ, f,
        one_mul]
      change (∑ j : Fin (r ⟨1, by decide⟩), if j.1 = 0 then (0 : ℝ) else 1) = 1
      have hr1 : r ⟨1, by decide⟩ = 2 := rfl
      have hj : (∑ j : Fin (r ⟨1, by decide⟩), if j.1 = 0 then (0 : ℝ) else 1) =
          ∑ j : Fin (r ⟨1, by decide⟩), if j = ⟨1, by decide⟩ then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hj2 : j.1 < 2 := hr1 ▸ j.2
          by_cases h0 : j.1 = 0
          · have hne : j ≠ ⟨1, by decide⟩ := fun h ↦ by
              have hv : j.1 = 1 := congr_arg Fin.val h
              omega
            simp [h0, hne]
          · have heq : j = ⟨1, by decide⟩ := Fin.ext (show j.1 = 1 by omega)
            simp [heq]
      rw [hj]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have heval₁ : G₁.eval = f := eval_eq_of_satisfiesCDE hG₁
  have heval₂ : G₂.eval = f := eval_eq_of_satisfiesCDE hG₂
  have hne : G₁ ≠ G₂ := by
    intro heq
    have hval := congr_fun (congr_fun (congr_fun (congr_fun (congr_arg TTDecomposition.cores heq)
      ⟨1, by omega⟩) ⟨0, by decide⟩) ⟨0, by decide⟩) ⟨0, by decide⟩
    simp [G₁, G₂] at hval
  have hadmits : AdmitsTTWithRanks r f :=
    (admitsTTWithRanks_iff_eval r f).mpr ⟨rfl, rfl, G₁, heval₁⟩
  exact ⟨hadmits, hrange, G₁, G₂, hne, hG₁, hG₂, heval₁, heval₂⟩

private def ghzWitnessTT :
    TTDecomposition 3 (![2, 2, 2] : Fin 3 → ℕ) (![1, 2, 2, 1] : Fin 4 → ℕ) ℝ where
  cores
    | ⟨0, _⟩, _, x, α => if x.1 = α.1 then 1 else 0
    | ⟨1, _⟩, γ, x, α => if γ.1 = x.1 ∧ x.1 = α.1 then 1 else 0
    | ⟨2, _⟩, γ, x, _ => if γ.1 = x.1 then 1 else 0

private def ghzWitnessFun : ((q : Fin 3) → Fin ((![2, 2, 2] : Fin 3 → ℕ) q)) → ℝ :=
  fun i ↦ if (i 0).1 = (i 1).1 ∧ (i 1).1 = (i 2).1 then 1 else 0

private lemma ghzWitnessTT_eval :
    have : NeZero ((![1, 2, 2, 1] : Fin 4 → ℕ) 0) := ⟨by decide⟩
    have : NeZero ((![1, 2, 2, 1] : Fin 4 → ℕ) (Fin.last 3)) := ⟨by decide⟩
    ghzWitnessTT.eval = ghzWitnessFun := by
  intro _ _
  funext i
  rw [TTDecomposition.eval_def, TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
    TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul]
  simp only [Matrix.mul_apply, TTDecomposition.slice_apply]
  change ∑ x : Fin 2, (∑ y : Fin 2,
      ghzWitnessTT.cores 0 ⟨0, by decide⟩ (i 0) y * ghzWitnessTT.cores 1 y (i 1) x) *
    ghzWitnessTT.cores 2 x (i 2) ⟨0, by decide⟩ = ghzWitnessFun i
  rcases h0 : i 0 with ⟨_ | _ | _, hi0⟩ <;> try (exfalso; dsimp at hi0; omega)
  all_goals
    rcases h1 : i 1 with ⟨_ | _ | _, hi1⟩ <;> try (exfalso; dsimp at hi1; omega)
  all_goals
    rcases h2 : i 2 with ⟨_ | _ | _, hi2⟩ <;> try (exfalso; dsimp at hi2; omega)
  all_goals
    simp [Fin.sum_univ_two, ghzWitnessTT, ghzWitnessFun, h0, h1, h2]

private lemma ghzWitnessFun_hasTTRank :
    HasTTRank (![1, 2, 2, 1] : Fin 4 → ℕ) ghzWitnessFun := by
  let n : Fin 3 → ℕ := ![2, 2, 2]
  let r : Fin 4 → ℕ := ![1, 2, 2, 1]
  have : NeZero (r 0) := ⟨by decide⟩
  have : NeZero (r (Fin.last 3)) := ⟨by decide⟩
  have hTeval : ghzWitnessTT.eval = ghzWitnessFun := ghzWitnessTT_eval
  have hTne : ghzWitnessTT.eval ≠ 0 := by
    intro h0
    have h := congr_fun h0 (fun q ↦ ⟨0, by fin_cases q <;> decide⟩)
    rw [hTeval] at h
    simp [ghzWitnessFun] at h
  rw [← hTeval]
  refine hasTTRank_eval_of_isUnit_contractions ghzWitnessTT rfl rfl hTne fun k hk0 hkd ↦ ?_
  rcases (show k = ⟨1, by decide⟩ ∨ k = ⟨2, by decide⟩ from by
    rcases k with ⟨kv, hkv⟩; dsimp only at hk0 hkd
    rcases (by omega : kv = 1 ∨ kv = 2) with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])
    with rfl | rfl
  · let I : Fin (r ⟨1, by decide⟩) → (q : Fin 3) → Fin (n q) :=
      fun α q ↦ ⟨α.1, by have := α.2; fin_cases q <;> exact this⟩
    refine ⟨I, I, ?_, ?_⟩
    · have hmat : (Matrix.of fun α γ : Fin (r ⟨1, by decide⟩) ↦
          ghzWitnessTT.prefixMat 1 (by decide) (I α) ⟨0, by decide⟩ γ) = 1 := by
        ext α γ
        rw [Matrix.of_apply, TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero,
          Matrix.one_mul, TTDecomposition.slice_apply, Matrix.one_apply]
        rcases α with ⟨_ | _ | _, hα⟩ <;> rcases γ with ⟨_ | _ | _, hγ⟩ <;>
          try (exfalso; dsimp [r] at hα hγ; omega)
        all_goals simp [ghzWitnessTT, I]
      rw [hmat, Matrix.det_one]
      exact isUnit_one
    · have hmat : (Matrix.of fun γ β : Fin (r ⟨1, by decide⟩) ↦
          ghzWitnessTT.suffixMat 1 (by decide) (I β) γ ⟨0, by decide⟩) = 1 := by
        ext γ β
        rw [Matrix.of_apply, ghzWitnessTT.suffixMat_eq_slice_mul 1 (by decide),
          ghzWitnessTT.suffixMat_eq_slice_mul 2 (by decide), ghzWitnessTT.suffixMat_last,
          Matrix.mul_one, Matrix.mul_apply, Matrix.one_apply]
        simp only [TTDecomposition.slice_apply]
        change ∑ x : Fin 2, ghzWitnessTT.cores 1 γ (I β 1) x *
          ghzWitnessTT.cores 2 x (I β 2) ⟨0, by decide⟩ = if γ = β then 1 else 0
        rcases γ with ⟨_ | _ | _, hγ⟩ <;> rcases β with ⟨_ | _ | _, hβ⟩ <;>
          try (exfalso; dsimp [r] at hγ hβ; omega)
        all_goals simp [Fin.sum_univ_two, ghzWitnessTT, I]
      rw [hmat, Matrix.det_one]
      exact isUnit_one
  · let I : Fin (r ⟨2, by decide⟩) → (q : Fin 3) → Fin (n q) :=
      fun α q ↦ ⟨α.1, by have := α.2; fin_cases q <;> exact this⟩
    refine ⟨I, I, ?_, ?_⟩
    · have hmat : (Matrix.of fun α γ : Fin (r ⟨2, by decide⟩) ↦
          ghzWitnessTT.prefixMat 2 (by decide) (I α) ⟨0, by decide⟩ γ) = 1 := by
        ext α γ
        rw [Matrix.of_apply, TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
          TTDecomposition.prefixMat_zero, Matrix.one_mul, Matrix.mul_apply, Matrix.one_apply]
        simp only [TTDecomposition.slice_apply]
        change ∑ x : Fin 2, ghzWitnessTT.cores 0 ⟨0, by decide⟩ (I α 0) x *
          ghzWitnessTT.cores 1 x (I α 1) γ = if α = γ then 1 else 0
        rcases α with ⟨_ | _ | _, hα⟩ <;> rcases γ with ⟨_ | _ | _, hγ⟩ <;>
          try (exfalso; dsimp [r] at hα hγ; omega)
        all_goals simp [Fin.sum_univ_two, ghzWitnessTT, I]
      rw [hmat, Matrix.det_one]
      exact isUnit_one
    · have hmat : (Matrix.of fun γ β : Fin (r ⟨2, by decide⟩) ↦
          ghzWitnessTT.suffixMat 2 (by decide) (I β) γ ⟨0, by decide⟩) = 1 := by
        ext γ β
        rw [Matrix.of_apply, ghzWitnessTT.suffixMat_eq_slice_mul 2 (by decide),
          ghzWitnessTT.suffixMat_last, Matrix.mul_one, TTDecomposition.slice_apply,
          Matrix.one_apply]
        rcases γ with ⟨_ | _ | _, hγ⟩ <;> rcases β with ⟨_ | _ | _, hβ⟩ <;>
          try (exfalso; dsimp [r] at hγ hβ; omega)
        all_goals simp [ghzWitnessTT, I]
      rw [hmat, Matrix.det_one]
      exact isUnit_one

/-- **Non-degenerate intended-domain witness (`d = 3`, `n = ![2, 2, 2]`, `r = ![1, 2, 2, 1]`)**:
the GHZ/diagonal tensor `f(i₀, i₁, i₂) = 1` if `i₀ = i₁ = i₂` else `0` over `ℝ` has exact TT rank
`![1, 2, 2, 1]`, admits explicit interior factors `Φ₁, Φ₂` with exact column spaces, and
satisfies every hypothesis of `existsUnique_satisfiesCDE_of_hasTTRank`. -/
theorem exists_unique_cde_witness_fin_three :
    let n : Fin 3 → ℕ := ![2, 2, 2]
    let r : Fin 4 → ℕ := ![1, 2, 2, 1]
    let f : ((q : Fin 3) → Fin (n q)) → ℝ :=
      fun i ↦ if (i 0).1 = (i 1).1 ∧ (i 1).1 = (i 2).1 then 1 else 0
    have : NeZero (r 0) := ⟨by decide⟩
    have : NeZero (r (Fin.last 3)) := ⟨by decide⟩
    ∃ (Φ : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < 3) →
        Matrix (PrefixIdx 3 n k) (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) ℝ),
      HasTTRank r f ∧
      (∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < 3),
        LinearMap.range (Φ k hk0 hkd).mulVecLin =
          LinearMap.range (prefixUnfolding f k).mulVecLin) ∧
      ∃! G : TTDecomposition 3 n r ℝ,
        SatisfiesCDE (by decide : 2 ≤ 3) f r rfl rfl Φ G ∧ G.eval = f := by
  intro n r f _ _
  have hTeval : ghzWitnessTT.eval = f := ghzWitnessTT_eval
  have hTT : HasTTRank r f := ghzWitnessFun_hasTTRank
  let Φ : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < 3) →
      Matrix (PrefixIdx 3 n k) (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) ℝ :=
    fun k _ hkd ↦ prefixUnfoldingFactor ghzWitnessTT k hkd.le
  have hrange : ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < 3),
      LinearMap.range (Φ k hk0 hkd).mulVecLin =
        LinearMap.range (prefixUnfolding f k).mulVecLin := by
    intro k hk0 hkd
    have hfac : prefixUnfolding f k =
        prefixUnfoldingFactor ghzWitnessTT k hkd.le *
          suffixUnfoldingFactor ghzWitnessTT k hkd.le := by
      rw [← hTeval]
      exact prefixUnfolding_eval_eq_mul ghzWitnessTT k hkd.le
    have hle : LinearMap.range (prefixUnfolding f k).mulVecLin ≤
        LinearMap.range (Φ k hk0 hkd).mulVecLin := by
      rw [hfac, Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    have hfin_eq : Module.finrank ℝ (LinearMap.range (prefixUnfolding f k).mulVecLin) =
        Module.finrank ℝ (LinearMap.range (Φ k hk0 hkd).mulVecLin) := by
      have h1 : Module.finrank ℝ (LinearMap.range (prefixUnfolding f k).mulVecLin) =
          r ⟨k, Nat.lt_succ_of_le hkd.le⟩ := hTT.2.2 ⟨k, Nat.lt_succ_of_le hkd.le⟩
      have h2 : Module.finrank ℝ (LinearMap.range (Φ k hk0 hkd).mulVecLin) ≤
          r ⟨k, Nat.lt_succ_of_le hkd.le⟩ := by
        simpa [Matrix.rank] using (Φ k hk0 hkd).rank_le_card_width
      have h3 : Module.finrank ℝ (LinearMap.range (prefixUnfolding f k).mulVecLin) ≤
          Module.finrank ℝ (LinearMap.range (Φ k hk0 hkd).mulVecLin) :=
        Submodule.finrank_mono hle
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hle hfin_eq).symm
  exact ⟨Φ, hTT, hrange,
    existsUnique_satisfiesCDE_of_hasTTRank (hd := (by decide : 2 ≤ 3)) hTT Φ hrange⟩

end Witnesses

end Papers.arxiv_2501_06300

