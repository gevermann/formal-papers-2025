module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Gagneux, Mathurin Massias, and Emmanuel
   Soubies, "Proximal Operators of Sorted Nonconvex Penalties", arXiv:2506.15315 (v1),
   https://arxiv.org/abs/2506.15315v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15315.GlobalCandidates

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation

/-!
# Decomposed PAV (D-PAV) Algorithm and 2D Exactness

Formalization of the Decomposed PAV (D-PAV) algorithm and the 2D
sorted-$\ell_{1/2}$ OSCAR counterexample from Section IV-C of
`arXiv:2506.15315v1`, building on the necessary conditions and last-block recovery proved in
`Papers.arxiv-2506.15315.GlobalCandidates`:

1. Prefix candidate enumeration `dpavPrefixCandidate` and `dpavCandidateFinset`.
2. Sequential D-PAV cone solver `dpavCone` and full `ℝ^p` solver `dpavAlgo`, with objective
   dominance over `0` and `pavAlgo`.
3. Exact global optimality of `dpavCone` and `dpavAlgo` in dimension `p = 2` under
   `IsGlobalMinWeightRegime` (`dpavCone_mem_globalMinSet_dim_two`,
   `dpavAlgo_mem_proxMapReal_dim_two`, `dpavAlgo_lqKernel_oscarWeights_mem_proxMapReal_dim_two`).
4. Explicit 2D sorted-$\ell_{1/2}$ OSCAR witness where `pavAlgo` reaches a strictly suboptimal
   local minimizer while `dpavCone` recovers a global minimizer
   (`exists_lq_oscar_pavAlgo_suboptimal_dpavCone_globalMin_dim_two`).

## Main declarations

* `Papers.arxiv_2506_15315.dpavPrefixCandidate`,
  `Papers.arxiv_2506_15315.dpavCandidateFinset`,
  `Papers.arxiv_2506_15315.dpavCone`, `Papers.arxiv_2506_15315.dpavAlgo`
* `Papers.arxiv_2506_15315.nonconvProxObj_dpavCone_le_prefixCandidate`,
  `Papers.arxiv_2506_15315.nonconvProxObj_dpavCone_le_zero`,
  `Papers.arxiv_2506_15315.nonconvProxObj_dpavCone_le_pavAlgo`,
  `Papers.arxiv_2506_15315.dpavAlgo_mem_proxMapReal_of_dpavCone_mem_globalMinSet`
* `Papers.arxiv_2506_15315.globalCandidateSet_subset_dpavCandidateFinset_dim_two`,
  `Papers.arxiv_2506_15315.dpavCone_mem_globalMinSet_dim_two`,
  `Papers.arxiv_2506_15315.dpavAlgo_mem_proxMapReal_dim_two`,
  `Papers.arxiv_2506_15315.dpavAlgo_lqKernel_oscarWeights_mem_proxMapReal_dim_two`,
  `Papers.arxiv_2506_15315.exists_lq_oscar_pavAlgo_suboptimal_dpavCone_globalMin_dim_two`

## Source correspondence

Read against `TSP_clean.tex` (`arXiv:2506.15315v1`, Section IV-C):

* `\label{algo:sorted_ell_q}`, `\label{fig:counter_ex}`: `dpavPrefixCandidate`,
  `dpavCandidateFinset`, `dpavCone`, `dpavAlgo`, `nonconvProxObj_dpavCone_le_prefixCandidate`,
  `nonconvProxObj_dpavCone_le_zero`, `nonconvProxObj_dpavCone_le_pavAlgo`,
  `dpavCone_mem_globalMinSet_dim_two`, `dpavAlgo_mem_proxMapReal_dim_two`,
  `dpavAlgo_lqKernel_oscarWeights_mem_proxMapReal_dim_two`,
  `exists_lq_oscar_pavAlgo_suboptimal_dpavCone_globalMin_dim_two`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set Topology

namespace Papers.arxiv_2506_15315

section DecomposedPAV

/-- The `k`-th prefix candidate (`0 ≤ k ≤ p`) in the Decomposed PAV algorithm: run `pavAlgo` with
`nonconvChi` on the `k`-prefix `(y_{[k]}, lam_{[k]})` and pad indices `i ≥ k` with `0`. -/
noncomputable def dpavPrefixCandidate {p : ℕ} (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (k : ℕ) (hk : k ≤ p) : EuclideanSpace ℝ (Fin p) :=
  zeroPadCandidate hk
    (WithLp.toLp 2
      (pavAlgo (nonconvChi ψ₀ (prefixVec lam k hk) (prefixVec (fun i ↦ y i) k hk))))

theorem dpavPrefixCandidate_def {p : ℕ} (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (k : ℕ) (hk : k ≤ p) :
    dpavPrefixCandidate ψ₀ lam y k hk =
      zeroPadCandidate hk
        (WithLp.toLp 2
          (pavAlgo (nonconvChi ψ₀ (prefixVec lam k hk) (prefixVec (fun i ↦ y i) k hk)))) := by
  rw [dpavPrefixCandidate]

/-- For `k = 0`, `dpavPrefixCandidate` is the zero vector `0`. -/
@[simp]
theorem dpavPrefixCandidate_zero {p : ℕ} (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (hk : 0 ≤ p) :
    dpavPrefixCandidate ψ₀ lam y 0 hk = 0 := by
  ext i
  rw [dpavPrefixCandidate_def, zeroPadCandidate_apply_of_ge hk _ (Nat.zero_le _)]
  simp

/-- For `k = p`, `dpavPrefixCandidate` coincides with the full PAV output `pavAlgo`. -/
theorem dpavPrefixCandidate_self {p : ℕ} (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    dpavPrefixCandidate ψ₀ lam y p le_rfl =
      WithLp.toLp 2 (pavAlgo (nonconvChi ψ₀ lam (fun i ↦ y i))) := by
  have hlam_eq : prefixVec lam p le_rfl = lam := by ext i; simp
  have hy_eq : prefixVec (fun i ↦ y i) p le_rfl = fun i ↦ y i := by ext i; simp
  ext i
  rw [dpavPrefixCandidate_def, zeroPadCandidate_apply_of_lt le_rfl _ i.isLt, hlam_eq, hy_eq]

/-- Every `dpavPrefixCandidate` belongs to `nonnegAntitoneCone p`. -/
theorem dpavPrefixCandidate_mem_cone {p : ℕ} (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (k : ℕ) (hk : k ≤ p) :
    dpavPrefixCandidate ψ₀ lam y k hk ∈ nonnegAntitoneCone p := by
  rw [dpavPrefixCandidate_def]
  exact zeroPadCandidate_mem_cone hk
    (mem_nonnegAntitoneCone_iff.mpr ⟨pavAlgo_antitone _, pavAlgo_nonneg _⟩)

/-- Finite set of all `p + 1` prefix candidates (`k = 0, 1, ..., p`) explored by D-PAV. -/
noncomputable def dpavCandidateFinset {p : ℕ} (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) : Finset (EuclideanSpace ℝ (Fin p)) :=
  @Finset.image (Fin (p + 1)) (EuclideanSpace ℝ (Fin p)) (Classical.decEq _)
    (fun idx ↦ dpavPrefixCandidate ψ₀ lam y idx.val (Nat.le_of_lt_succ idx.isLt))
    (Finset.univ : Finset (Fin (p + 1)))

theorem dpavCandidateFinset_def {p : ℕ} (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    dpavCandidateFinset ψ₀ lam y =
      @Finset.image (Fin (p + 1)) (EuclideanSpace ℝ (Fin p)) (Classical.decEq _)
        (fun idx ↦ dpavPrefixCandidate ψ₀ lam y idx.val (Nat.le_of_lt_succ idx.isLt))
        (Finset.univ : Finset (Fin (p + 1))) := by
  rw [dpavCandidateFinset]

theorem mem_dpavCandidateFinset_iff {p : ℕ} {ψ₀ : ℝ → ℝ} {lam : Fin p → ℝ}
    {y x : EuclideanSpace ℝ (Fin p)} :
    x ∈ dpavCandidateFinset ψ₀ lam y ↔
      ∃ (k : ℕ) (hk : k ≤ p), dpavPrefixCandidate ψ₀ lam y k hk = x := by
  rw [dpavCandidateFinset_def, @Finset.mem_image _ _ (Classical.decEq _)]
  constructor
  · rintro ⟨idx, _, h⟩; exact ⟨idx.val, Nat.le_of_lt_succ idx.isLt, h⟩
  · rintro ⟨k, hk, h⟩; exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, Finset.mem_univ _, h⟩

/-- Every `dpavPrefixCandidate` (`k ≤ p`) belongs to `dpavCandidateFinset`. -/
theorem dpavPrefixCandidate_mem_dpavCandidateFinset {p : ℕ} (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (k : ℕ) (hk : k ≤ p) :
    dpavPrefixCandidate ψ₀ lam y k hk ∈ dpavCandidateFinset ψ₀ lam y :=
  mem_dpavCandidateFinset_iff.mpr ⟨k, hk, rfl⟩

/-- Sequential Decomposed PAV (D-PAV) solver on `nonnegAntitoneCone p`: scans `k = 1, ..., p`
starting from the `k = 0` zero candidate and
retains the prefix candidate achieving the smallest value of `nonconvProxObj`. -/
noncomputable def dpavCone {p : ℕ} (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  Fin.foldl p
    (fun best (m : Fin p) ↦
      let cand := dpavPrefixCandidate ψ₀ lam y (m.val + 1) m.isLt
      @ite _ (nonconvProxObj ψ₀ lam y cand < nonconvProxObj ψ₀ lam y best)
        (Classical.propDecidable _) cand best)
    (dpavPrefixCandidate ψ₀ lam y 0 (Nat.zero_le p))

theorem dpavCone_def {p : ℕ} (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    dpavCone ψ₀ lam y =
      Fin.foldl p
        (fun best (m : Fin p) ↦
          let cand := dpavPrefixCandidate ψ₀ lam y (m.val + 1) m.isLt
          @ite _ (nonconvProxObj ψ₀ lam y cand < nonconvProxObj ψ₀ lam y best)
            (Classical.propDecidable _) cand best)
        (dpavPrefixCandidate ψ₀ lam y 0 (Nat.zero_le p)) := by
  rw [dpavCone]

private lemma foldl_argmin_props {α : Type*} (obj : α → ℝ) :
    ∀ (n : ℕ) (cands : Fin (n + 1) → α),
      let res := Fin.foldl n
        (fun best (m : Fin n) ↦
          let c := cands m.succ
          @ite _ (obj c < obj best) (Classical.propDecidable _) c best)
        (cands 0)
      (∃ idx : Fin (n + 1), res = cands idx) ∧ ∀ idx : Fin (n + 1), obj res ≤ obj (cands idx)
  | 0, cands => by
    simp only [Fin.foldl_zero]
    exact ⟨⟨0, rfl⟩, fun idx ↦ by rw [Fin.eq_zero idx]⟩
  | n + 1, cands => by
    simp only [Fin.foldl_succ_last]
    have hcongr : (fun best (i : Fin n) ↦
        @ite _ (obj (cands i.castSucc.succ) < obj best) (Classical.propDecidable _)
          (cands i.castSucc.succ) best) =
        (fun best (i : Fin n) ↦
          @ite _ (obj ((fun j : Fin (n + 1) ↦ cands j.castSucc) i.succ) < obj best)
            (Classical.propDecidable _)
            ((fun j : Fin (n + 1) ↦ cands j.castSucc) i.succ) best) := by
      ext best i; rw [Fin.succ_castSucc]
    have h0 : cands 0 = (fun j : Fin (n + 1) ↦ cands j.castSucc) 0 := rfl
    rw [hcongr, h0]
    obtain ⟨⟨j₀, hj₀⟩, hle_prev⟩ :=
      foldl_argmin_props obj n (fun j : Fin (n + 1) ↦ cands j.castSucc)
    set prev := Fin.foldl n
      (fun best (i : Fin n) ↦
        @ite _ (obj ((fun j : Fin (n + 1) ↦ cands j.castSucc) i.succ) < obj best)
          (Classical.propDecidable _)
          ((fun j : Fin (n + 1) ↦ cands j.castSucc) i.succ) best)
      ((fun j : Fin (n + 1) ↦ cands j.castSucc) 0)
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [hlast]
    by_cases hlt : obj (cands (Fin.last (n + 1))) < obj prev
    · rw [ite_eq_left hlt]
      refine ⟨⟨Fin.last (n + 1), rfl⟩, fun idx ↦ ?_⟩
      rcases Fin.eq_castSucc_or_eq_last idx with ⟨j, rfl⟩ | rfl
      · exact hlt.le.trans (hle_prev j)
      · exact le_rfl
    · rw [ite_eq_right hlt]
      refine ⟨⟨j₀.castSucc, hj₀⟩, fun idx ↦ ?_⟩
      rcases Fin.eq_castSucc_or_eq_last idx with ⟨j, rfl⟩ | rfl
      · exact hle_prev j
      · exact not_lt.mp hlt

/-- `dpavCone` selects one of the candidates in `dpavCandidateFinset`. -/
theorem dpavCone_mem_dpavCandidateFinset {p : ℕ} (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    dpavCone ψ₀ lam y ∈ dpavCandidateFinset ψ₀ lam y := by
  let cands : Fin (p + 1) → EuclideanSpace ℝ (Fin p) := fun idx ↦
    dpavPrefixCandidate ψ₀ lam y idx.val (Nat.le_of_lt_succ idx.isLt)
  obtain ⟨⟨idx, hidx⟩, _⟩ := foldl_argmin_props (nonconvProxObj ψ₀ lam y) p cands
  have heq : dpavCone ψ₀ lam y = cands idx := by
    rw [dpavCone_def]; exact hidx
  rw [heq]
  exact dpavPrefixCandidate_mem_dpavCandidateFinset ψ₀ lam y idx.val (Nat.le_of_lt_succ idx.isLt)

/-- `dpavCone` always outputs a feasible vector in `nonnegAntitoneCone p`. -/
theorem dpavCone_mem_cone {p : ℕ} (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    dpavCone ψ₀ lam y ∈ nonnegAntitoneCone p := by
  obtain ⟨k, hk, heq⟩ := mem_dpavCandidateFinset_iff.mp (dpavCone_mem_dpavCandidateFinset ψ₀ lam y)
  rw [← heq]
  exact dpavPrefixCandidate_mem_cone ψ₀ lam y k hk

/-- `dpavCone` achieves `nonconvProxObj` at most that of every `dpavPrefixCandidate`
(`0 ≤ k ≤ p`). -/
theorem nonconvProxObj_dpavCone_le_prefixCandidate {p : ℕ} (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (k : ℕ) (hk : k ≤ p) :
    nonconvProxObj ψ₀ lam y (dpavCone ψ₀ lam y) ≤
      nonconvProxObj ψ₀ lam y (dpavPrefixCandidate ψ₀ lam y k hk) := by
  let cands : Fin (p + 1) → EuclideanSpace ℝ (Fin p) := fun idx ↦
    dpavPrefixCandidate ψ₀ lam y idx.val (Nat.le_of_lt_succ idx.isLt)
  have hle := (foldl_argmin_props (nonconvProxObj ψ₀ lam y) p cands).2 ⟨k, Nat.lt_succ_of_le hk⟩
  rw [dpavCone_def]
  exact hle

/-- `dpavCone` achieves `nonconvProxObj` at most that of every candidate in
`dpavCandidateFinset`. -/
theorem nonconvProxObj_dpavCone_le_of_mem_dpavCandidateFinset {p : ℕ} {ψ₀ : ℝ → ℝ}
    {lam : Fin p → ℝ} {y cand : EuclideanSpace ℝ (Fin p)}
    (hcand : cand ∈ dpavCandidateFinset ψ₀ lam y) :
    nonconvProxObj ψ₀ lam y (dpavCone ψ₀ lam y) ≤ nonconvProxObj ψ₀ lam y cand := by
  obtain ⟨k, hk, rfl⟩ := mem_dpavCandidateFinset_iff.mp hcand
  exact nonconvProxObj_dpavCone_le_prefixCandidate ψ₀ lam y k hk

/-- `dpavCone` achieves `nonconvProxObj` at most that of the zero vector `0`. -/
theorem nonconvProxObj_dpavCone_le_zero {p : ℕ} (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    nonconvProxObj ψ₀ lam y (dpavCone ψ₀ lam y) ≤ nonconvProxObj ψ₀ lam y 0 := by
  simpa using nonconvProxObj_dpavCone_le_prefixCandidate ψ₀ lam y 0 (Nat.zero_le p)

/-- `dpavCone` achieves `nonconvProxObj` at most that of standard `pavAlgo` with `nonconvChi`. -/
theorem nonconvProxObj_dpavCone_le_pavAlgo {p : ℕ} (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    nonconvProxObj ψ₀ lam y (dpavCone ψ₀ lam y) ≤
      nonconvProxObj ψ₀ lam y (WithLp.toLp 2 (pavAlgo (nonconvChi ψ₀ lam (fun i ↦ y i)))) := by
  rw [← dpavPrefixCandidate_self ψ₀ lam y]
  exact nonconvProxObj_dpavCone_le_prefixCandidate ψ₀ lam y p le_rfl

/-- Full `ℝ^p` Decomposed PAV (D-PAV) algorithm: sorts `|y|` in
nonincreasing order via `Tuple.sortDesc`, runs `dpavCone` on `sortedAbs y`, applies the inverse
sorting permutation, and restores the coordinate signs of `y`. -/
noncomputable def dpavAlgo {p : ℕ} (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  signMul y (permVec (Tuple.sortDesc (fun i ↦ |y i|))⁻¹
    (dpavCone ψ₀ lam (WithLp.toLp 2 (sortedAbs y))))

theorem dpavAlgo_def {p : ℕ} (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    dpavAlgo ψ₀ lam y =
      signMul y (permVec (Tuple.sortDesc (fun i ↦ |y i|))⁻¹
        (dpavCone ψ₀ lam (WithLp.toLp 2 (sortedAbs y)))) := by
  rw [dpavAlgo]

/-- Whenever `dpavCone` finds a global minimizer on `sortedAbs y`, `dpavAlgo` returns an exact
element of `proxMapReal (sortedPenalty (separableKernel ψ₀) lam) 1 y`. -/
theorem dpavAlgo_mem_proxMapReal_of_dpavCone_mem_globalMinSet {p : ℕ} {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam : Fin p → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    {y : EuclideanSpace ℝ (Fin p)}
    (hglob : dpavCone ψ₀ lam (WithLp.toLp 2 (sortedAbs y)) ∈
      globalMinSet ψ₀ lam (WithLp.toLp 2 (sortedAbs y))) :
    dpavAlgo ψ₀ lam y ∈ proxMapReal (sortedPenalty (separableKernel ψ₀) lam) 1 y := by
  let y_s : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (sortedAbs y)
  have hy_s : y_s ∈ nonnegAntitoneCone p :=
    mem_nonnegAntitoneCone_iff.mpr ⟨sortedAbs_antitone y, sortedAbs_nonneg y⟩
  rw [← proxMapReal_inter_cone_eq_globalMinSet ψ₀ lam hy_s] at hglob
  rw [proxMapReal_sortedPenalty_eq_sign_perm_sortedAbs (isSortedPenaltyKernel_separableKernel hψ)
    hlam_nn zero_lt_one y (Tuple.sortDesc (fun i ↦ |y i|))
    (Tuple.antitone_sortDesc (fun i ↦ |y i|)), dpavAlgo_def]
  exact ⟨dpavCone ψ₀ lam y_s, hglob.1, rfl⟩

private lemma mem_localMinSet_dim_one_eq {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : Fin 1 → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i) {y : EuclideanSpace ℝ (Fin 1)}
    (hy : y ∈ nonnegAntitoneCone 1) {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ localMinSet ψ₀ lam y) :
    u = 0 ∨ u = WithLp.toLp 2 (pavAlgo (nonconvChi ψ₀ lam (fun i ↦ y i))) := by
  have hlam_anti : Antitone lam := fun i j _ ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]
  obtain ⟨hu_cone, hu_blocks⟩ := (mem_localMinSet_iff hψ hlam_anti hlam_nn hy).mp hu
  have huK := mem_nonnegAntitoneCone_iff.mp hu_cone
  let B₀ : Block 1 := Block.singleton 0
  have hmax₀ : IsMaximalBlock (fun i ↦ u i) B₀ :=
    ⟨fun i _ ↦ by rw [Fin.eq_zero i]; rfl,
     fun h ↦ absurd h (lt_irrefl 0),
     fun h ↦ by simp [B₀] at h⟩
  have hloc₀ := hu_blocks B₀ hmax₀
  have hlo : B₀.loFin = 0 := Fin.ext (Block.singleton_lo 0)
  rcases hloc₀.eq_nonconvChi_or_zero (huK.2 B₀.loFin) with hχ | h0
  · right
    rw [hlo] at hχ
    have hnn : ∀ B : Block 1, 0 ≤ nonconvChi ψ₀ lam (fun i ↦ y i) B := nonconvChi_nonneg hψ lam _
    obtain ⟨B_p, hB_p, _⟩ := pavBlocks_cover (nonconvChi ψ₀ lam (fun i ↦ y i)) 0
    have hBp_eq : B_p = B₀ := Block.ext
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (lt_of_le_of_lt B_p.lo_le_hi B_p.hi_lt)))
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ B_p.hi_lt))
    rw [hBp_eq] at hB_p
    have hpav0 : pavAlgo (nonconvChi ψ₀ lam (fun i ↦ y i)) 0 =
        nonconvChi ψ₀ lam (fun i ↦ y i) B₀ :=
      pavAlgo_eq_chi_of_nonneg _ hnn hB_p.1 (by simp [B₀])
    ext i; rw [Fin.eq_zero i]
    simpa [B₀, hpav0] using hχ
  · left
    rw [hlo] at h0
    ext i; rw [Fin.eq_zero i]
    exact h0

private lemma extendWithConst_dim_two_fst_eq_chi {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam : Fin 2 → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ nonnegAntitoneCone 2)
    {k : ℕ} (hk1 : k = 1) (hk : k ≤ 2) {iStar : Fin 2} (hi_val : iStar.val = k)
    {u : EuclideanSpace ℝ (Fin k)}
    (hu_loc : u ∈ localMinSet ψ₀ (prefixVec lam k hk) (prefixEuclid y k hk))
    (hfeas : ∀ hpos : 0 < k,
      nonconvChi ψ₀ lam (fun i ↦ y i) (tailBlock iStar) < u ⟨k - 1, Nat.sub_lt hpos Nat.one_pos⟩)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx_eq : x = extendWithConst hk (fun i ↦ u i)
      (nonconvChi ψ₀ lam (fun i ↦ y i) (tailBlock iStar))) :
    x 0 = nonconvChi ψ₀ lam (fun i ↦ y i) (Block.singleton 0) := by
  subst hk1
  have hpos : (0 : ℕ) < 1 := Nat.zero_lt_one
  have hu_pos : 0 < u 0 := (nonconvChi_nonneg hψ lam _ _).trans_lt (hfeas hpos)
  have hu_eq_pav : u = WithLp.toLp 2 (pavAlgo (nonconvChi ψ₀ (prefixVec lam 1 hk)
      (fun j ↦ prefixEuclid y 1 hk j))) := by
    rcases mem_localMinSet_dim_one_eq hψ (prefixVec_nonneg hlam_nn hk)
      (prefixEuclid_mem_cone hy hk) hu_loc with h0 | hpav
    · rw [h0] at hu_pos; simp at hu_pos
    · exact hpav
  rw [hx_eq, extendWithConst_apply_of_lt hk _ _ (by decide : (0 : Fin 2).val < 1), hu_eq_pav]
  change (WithLp.toLp 2 (pavAlgo (p := 1) _)) 0 = _
  change pavAlgo (p := 1) _ 0 = _
  have hnn1 : ∀ B : Block 1, 0 ≤ nonconvChi ψ₀ (prefixVec lam 1 hk)
      (fun j ↦ prefixEuclid y 1 hk j) B := nonconvChi_nonneg hψ _ _
  obtain ⟨B1, hB1, _⟩ := pavBlocks_cover (nonconvChi ψ₀ (prefixVec lam 1 hk)
    (fun j ↦ prefixEuclid y 1 hk j)) 0
  have hB1_eq : B1 = Block.singleton 0 := Block.ext
    (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (lt_of_le_of_lt B1.lo_le_hi B1.hi_lt)))
    (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ B1.hi_lt))
  rw [hB1_eq] at hB1
  rw [pavAlgo_eq_chi_of_nonneg _ hnn1 hB1.1 (by simp)]
  have hpre_eq : (fun j : Fin 1 ↦ prefixEuclid y 1 hk j) =
      prefixVec (fun j ↦ y j) 1 hk := by ext j; simp
  have hcast0 : Block.castLE hk (Block.singleton 0) = Block.singleton 0 :=
    Block.ext (by rw [Block.castLE_lo, Block.singleton_lo, Block.singleton_lo]; rfl)
      (by rw [Block.castLE_hi, Block.singleton_hi, Block.singleton_hi]; rfl)
  rw [hpre_eq, nonconvChi_prefixVec, hcast0]

/-- In dimension `p = 2`, every element of `globalCandidateSet` belongs to `dpavCandidateFinset`. -/
theorem globalCandidateSet_subset_dpavCandidateFinset_dim_two {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam : Fin 2 → ℝ} (hlam_anti : Antitone lam)
    (hlam_nn : ∀ i, 0 ≤ lam i) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ nonnegAntitoneCone 2) :
    globalCandidateSet (by decide : 0 < 2) ψ₀ lam y ⊆
      (dpavCandidateFinset ψ₀ lam y : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx
  rw [Finset.mem_coe]
  rcases mem_globalCandidateSet_iff.mp hx with ⟨u, hu_loc, hfeas, hx_eq⟩ | ⟨idx, u, hu_loc, hx_pad⟩
  · obtain ⟨_, _, hagree⟩ := pavAlgo_correct_last_block (by decide : 0 < 2) hψ hlam_anti hlam_nn
      hy hfeas hx_eq
    let iStar := optimalLastBlockStart (by decide : 0 < 2) ψ₀ lam y
    let χ := nonconvChi ψ₀ lam (fun i ↦ y i)
    have hx_pav : x = dpavPrefixCandidate ψ₀ lam y 2 le_rfl := by
      rw [dpavPrefixCandidate_self]
      rcases (show iStar.val = 0 ∨ iStar.val = 1 by have := iStar.isLt; omega) with hi0 | hi1
      · ext i
        have hmem : i ∈ (tailBlock iStar).finset := by
          rw [mem_tailBlock_finset_iff, hi0]; exact Nat.zero_le _
        exact (hagree i hmem).symm
      · ext i
        fin_cases i
        · have hx0 : x 0 = χ (Block.singleton 0) :=
            extendWithConst_dim_two_fst_eq_chi hψ hlam_nn hy hi1 _ rfl hu_loc hfeas hx_eq
          have hlast_eq := pavBlocks_getLast_lo_eq_optimalLastBlockStart
            (by decide : 0 < 2) hψ hlam_anti hlam_nn hy
          have hmem_tail : tailBlock iStar ∈ pavBlocks χ :=
            hlast_eq ▸ List.getLast_mem (pavBlocks_ne_nil χ (by decide))
          obtain ⟨B0, ⟨hB0_mem, h0_in⟩, _⟩ := pavBlocks_cover χ 0
          have hB0_lo : B0.lo = 0 := by
            have := (Block.mem_finset_iff B0 0).mp h0_in; omega
          have hB0_hi : B0.hi = 0 := by
            by_contra hne
            have hhi1 : B0.hi = 1 := by have := B0.hi_lt; omega
            have h1_in_B0 : (1 : Fin 2) ∈ B0.finset := by
              rw [Block.mem_finset_iff, hB0_lo, hhi1]; decide
            have h1_in_tail : (1 : Fin 2) ∈ (tailBlock iStar).finset := by
              rw [mem_tailBlock_finset_iff, hi1]; decide
            have hB_same := (pavBlocks_cover χ 1).unique ⟨hB0_mem, h1_in_B0⟩
              ⟨hmem_tail, h1_in_tail⟩
            have := congrArg Block.lo hB_same
            rw [hB0_lo, tailBlock_lo, hi1] at this; exact absurd this (by decide)
          have hB0_eq : B0 = Block.singleton 0 := Block.ext hB0_lo hB0_hi
          rw [hB0_eq] at hB0_mem
          have hpav0 : pavAlgo χ 0 = χ (Block.singleton 0) :=
            pavAlgo_eq_chi_of_nonneg χ (nonconvChi_nonneg hψ lam _) hB0_mem (by simp)
          dsimp only
          change x 0 = pavAlgo χ 0
          rw [hx0]; exact hpav0.symm
        · have h1_mem : (1 : Fin 2) ∈ (tailBlock iStar).finset := by
            rw [mem_tailBlock_finset_iff, hi1]; decide
          exact (hagree 1 h1_mem).symm
    rw [hx_pav]
    exact dpavPrefixCandidate_mem_dpavCandidateFinset ψ₀ lam y 2 le_rfl
  · fin_cases idx
    · have hx0 : x = dpavPrefixCandidate ψ₀ lam y 0 (Nat.zero_le 2) := by
        rw [dpavPrefixCandidate_zero]
        ext i; rw [hx_pad, zeroPadCandidate_apply_of_ge (Nat.zero_le 2) u (Nat.zero_le _)]; simp
      rw [hx0]
      exact dpavPrefixCandidate_mem_dpavCandidateFinset ψ₀ lam y 0 (Nat.zero_le 2)
    · rcases mem_localMinSet_dim_one_eq hψ (prefixVec_nonneg hlam_nn (by decide))
        (prefixEuclid_mem_cone hy (by decide)) hu_loc with h0 | hpav
      · have hx0 : x = dpavPrefixCandidate ψ₀ lam y 0 (Nat.zero_le 2) := by
          rw [dpavPrefixCandidate_zero, hx_pad, h0]
          ext i
          by_cases hi : i.val < 1
          · rw [zeroPadCandidate_apply_of_lt _ _ hi]; simp
          · rw [zeroPadCandidate_apply_of_ge _ _ (not_lt.mp hi)]; simp
        rw [hx0]
        exact dpavPrefixCandidate_mem_dpavCandidateFinset ψ₀ lam y 0 (Nat.zero_le 2)
      · have hx1 : x = dpavPrefixCandidate ψ₀ lam y 1 (by decide) := by
          have hpre_eq : (fun j : Fin 1 ↦ prefixEuclid y 1 (by decide) j) =
              prefixVec (fun j ↦ y j) 1 (by decide) := by ext j; simp
          rw [hx_pad, hpav, hpre_eq, dpavPrefixCandidate_def]
        rw [hx1]
        exact dpavPrefixCandidate_mem_dpavCandidateFinset ψ₀ lam y 1 (by decide)

/-- Exactness of `dpavCone` in dimension `p = 2`: under
`IsGlobalMinWeightRegime ψ₀ lam`, `dpavCone` is guaranteed to return a global minimizer on
`nonnegAntitoneCone 2`. -/
theorem dpavCone_mem_globalMinSet_dim_two {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : Fin 2 → ℝ} (hlam_anti : Antitone lam) (hlam_nn : ∀ i, 0 ≤ lam i)
    (hreg : IsGlobalMinWeightRegime ψ₀ lam) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ nonnegAntitoneCone 2) :
    dpavCone ψ₀ lam y ∈ globalMinSet ψ₀ lam y := by
  obtain ⟨xStar, hxStar⟩ := globalMinSet_nonempty hψ hlam_nn hy
  have hxStar_cand : xStar ∈ dpavCandidateFinset ψ₀ lam y :=
    globalCandidateSet_subset_dpavCandidateFinset_dim_two hψ hlam_anti hlam_nn hy
      (globalMinSet_subset_globalCandidateSet (by decide : 0 < 2) hψ hlam_anti hlam_nn hreg hy
        hxStar)
  have hle_star := nonconvProxObj_dpavCone_le_of_mem_dpavCandidateFinset hxStar_cand
  obtain ⟨_, hmin_star⟩ := mem_globalMinSet_iff.mp hxStar
  exact mem_globalMinSet_iff.mpr
    ⟨dpavCone_mem_cone ψ₀ lam y, fun z hz ↦ hle_star.trans (hmin_star hz)⟩

/-- Exactness of full `dpavAlgo` on `ℝ^2`: under `IsGlobalMinWeightRegime ψ₀ lam`, for every
`y : EuclideanSpace ℝ (Fin 2)`, `dpavAlgo ψ₀ lam y` belongs to the proximal set
`proxMapReal (sortedPenalty (separableKernel ψ₀) lam) 1 y`. -/
theorem dpavAlgo_mem_proxMapReal_dim_two {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : Fin 2 → ℝ} (hlam_anti : Antitone lam) (hlam_nn : ∀ i, 0 ≤ lam i)
    (hreg : IsGlobalMinWeightRegime ψ₀ lam) (y : EuclideanSpace ℝ (Fin 2)) :
    dpavAlgo ψ₀ lam y ∈ proxMapReal (sortedPenalty (separableKernel ψ₀) lam) 1 y := by
  have hy_s : (WithLp.toLp 2 (sortedAbs y) : EuclideanSpace ℝ (Fin 2)) ∈ nonnegAntitoneCone 2 :=
    mem_nonnegAntitoneCone_iff.mpr ⟨sortedAbs_antitone y, sortedAbs_nonneg y⟩
  exact dpavAlgo_mem_proxMapReal_of_dpavCone_mem_globalMinSet hψ hlam_nn
    (dpavCone_mem_globalMinSet_dim_two hψ hlam_anti hlam_nn hreg hy_s)

/-- Exactness of `dpavAlgo` in dimension `p = 2` for the sorted $\ell_q$ penalty ($0 < q < 1$) with
OSCAR weights `oscarWeights α β` (`α ≥ 0`, `β ≥ 0`). -/
theorem dpavAlgo_lqKernel_oscarWeights_mem_proxMapReal_dim_two {q α β : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 ≤ α) (hβ : 0 ≤ β) (y : EuclideanSpace ℝ (Fin 2)) :
    dpavAlgo (lqKernel q) (oscarWeights α β) y ∈
      proxMapReal (sortedPenalty (separableKernel (lqKernel q)) (oscarWeights α β)) 1 y :=
  dpavAlgo_mem_proxMapReal_dim_two (isNonconvexScalarPenalty_lqKernel hq0 hq1)
    (oscarWeights_antitone hβ) (oscarWeights_nonneg hα hβ)
    (isGlobalMinWeightRegime_lqKernel_oscarWeights hq0 hq1 hα hβ) y

/-- Concrete 2D sorted-$\ell_{1/2}$ OSCAR witness for Figure 4: there
exists `y ∈ nonnegAntitoneCone 2` under `lam = oscarWeights 1 1` (`![2, 1]`) such that standard
`pavAlgo` returns a local minimizer with strictly suboptimal objective value (missing a zero last
block), whereas `dpavCone` strictly improves on `pavAlgo` and recovers an exact global minimizer. -/
theorem exists_lq_oscar_pavAlgo_suboptimal_dpavCone_globalMin_dim_two :
    let ψ₀ := lqKernel (1 / 2 : ℝ)
    let lam : Fin 2 → ℝ := oscarWeights 1 1
    ∃ y : EuclideanSpace ℝ (Fin 2),
      y ∈ nonnegAntitoneCone 2 ∧
      WithLp.toLp 2 (pavAlgo (nonconvChi ψ₀ lam (fun i ↦ y i))) ∈ localMinSet ψ₀ lam y ∧
      WithLp.toLp 2 (pavAlgo (nonconvChi ψ₀ lam (fun i ↦ y i))) ∉ globalMinSet ψ₀ lam y ∧
      dpavCone ψ₀ lam y ∈ globalMinSet ψ₀ lam y ∧
      nonconvProxObj ψ₀ lam y (dpavCone ψ₀ lam y) <
        nonconvProxObj ψ₀ lam y (WithLp.toLp 2 (pavAlgo (nonconvChi ψ₀ lam (fun i ↦ y i)))) := by
  dsimp only
  set ψ₀ := lqKernel (1 / 2 : ℝ)
  set lam : Fin 2 → ℝ := oscarWeights 1 1
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hψ : IsNonconvexScalarPenalty ψ₀ := isNonconvexScalarPenalty_lqKernel hq0 hq1
  have hlam_anti : Antitone lam := oscarWeights_antitone zero_le_one
  have hlam_nn : ∀ i, 0 ≤ lam i := oscarWeights_nonneg zero_le_one zero_le_one
  have hreg : IsGlobalMinWeightRegime ψ₀ lam :=
    isGlobalMinWeightRegime_lqKernel_oscarWeights hq0 hq1 zero_le_one zero_le_one
  have hlam0 : lam 0 = 2 := by simp [lam, oscarWeights_apply]
  have hlam1 : lam 1 = 1 := by simp [lam, oscarWeights_apply]; norm_num
  have hm1_pos : 0 < inflectionPoint ψ₀ 1 := by
    rw [inflectionPoint_lqKernel hq0 hq1 one_pos]; positivity
  have htau1_lt_T1 : localThreshold ψ₀ 1 < globalThreshold ψ₀ 1 :=
    localThreshold_lt_globalThreshold_of_pos hψ one_pos hm1_pos
  let y₁ := (localThreshold ψ₀ 1 + globalThreshold ψ₀ 1) / 2
  have hy₁_gt_tau : localThreshold ψ₀ 1 < y₁ := by dsimp [y₁]; linarith
  have hy₁_lt_T : y₁ < globalThreshold ψ₀ 1 := by dsimp [y₁]; linarith
  have hy₁_nn : 0 ≤ y₁ := ((localThreshold_pos hψ one_pos).trans hy₁_gt_tau).le
  let r₁ := posLocalMin ψ₀ 1 y₁
  have hr₁_pos : 0 < r₁ := posLocalMin_pos hψ one_pos hy₁_gt_tau
  let b := max (r₁ + 1) (inflectionPoint ψ₀ 2 + 1)
  have hb_gt_m2 : inflectionPoint ψ₀ 2 < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hb_gt_r₁ : r₁ < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hb_pos : 0 < b := hr₁_pos.trans hb_gt_r₁
  let yb := b + 2 * deriv ψ₀ b
  have hyb_gt_tau2 : localThreshold ψ₀ 2 < yb :=
    gt_localThreshold_of_gt_inflectionPoint hψ two_pos hb_gt_m2
  have hb_eq : posLocalMin ψ₀ 2 yb = b :=
    (eq_posLocalMin_of_scalarProxDeriv_eq_zero hψ two_pos hb_gt_m2.le hb_pos
      (by rw [scalarProxDeriv_eq]; dsimp [yb]; ring)).symm
  let y₀ := max y₁ yb
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y₀, y₁]
  have hy_cone : y ∈ nonnegAntitoneCone 2 := by
    rw [mem_nonnegAntitoneCone_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j
      · exact le_rfl
      · exact le_max_left y₁ yb
      · exact absurd hij (by decide)
      · exact le_rfl
    · fin_cases i
      · exact hy₁_nn.trans (le_max_left y₁ yb)
      · exact hy₁_nn
  have hy₀_gt_tau2 : localThreshold ψ₀ 2 < y₀ := hyb_gt_tau2.trans_le (le_max_right y₁ yb)
  set χ := nonconvChi ψ₀ lam (fun i ↦ y i)
  have hχ0 : χ (Block.singleton 0) = posLocalMin ψ₀ 2 y₀ := by
    rw [show χ (Block.singleton 0) = nonconvChi ψ₀ lam (fun i ↦ y i) (Block.singleton 0) from rfl,
      nonconvChi_def]
    simp [y, hlam0, hy₀_gt_tau2]
  have hχ1 : χ (Block.singleton 1) = r₁ := by
    rw [show χ (Block.singleton 1) = nonconvChi ψ₀ lam (fun i ↦ y i) (Block.singleton 1) from rfl,
      nonconvChi_def]
    simp [y, hlam1, hy₁_gt_tau, r₁]
  have hr₀_ge_b : b ≤ posLocalMin ψ₀ 2 y₀ := by
    rw [← hb_eq]
    exact (posLocalMin_strictMonoOn_y hψ two_pos).monotoneOn hyb_gt_tau2.le hy₀_gt_tau2.le
      (le_max_right y₁ yb)
  have hχ1_lt_χ0 : χ (Block.singleton 1) < χ (Block.singleton 0) := by
    rw [hχ1, hχ0]; exact hb_gt_r₁.trans_le hr₀_ge_b
  have hpav_blocks : pavBlocks χ = [Block.singleton 0, Block.singleton 1] := by
    have hstk1 : pavStackAux χ 1 (by decide) = [Block.singleton 0] := rfl
    have hstk2 : pavStackAux χ 2 le_rfl =
        pavInsert χ (Block.singleton 1) [Block.singleton 0] := rfl
    have hnot_le : ¬ χ (Block.singleton 0) ≤ χ (Block.singleton 1) := not_le_of_gt hχ1_lt_χ0
    have hins : pavInsert χ (Block.singleton 1) [Block.singleton 0] =
        [Block.singleton 1, Block.singleton 0] := by
      change (if h : (Block.singleton (0 : Fin 2)).hi + 1 = (Block.singleton (1 : Fin 2)).lo then
        @ite _ (χ (Block.singleton 0) ≤ χ (Block.singleton 1)) (Classical.propDecidable _)
          (pavInsert χ ((Block.singleton 0).merge (Block.singleton 1) h) [])
          [Block.singleton 1, Block.singleton 0]
      else [Block.singleton 1, Block.singleton 0]) = [Block.singleton 1, Block.singleton 0]
      have hadj : (Block.singleton (0 : Fin 2)).hi + 1 = (Block.singleton (1 : Fin 2)).lo := rfl
      simp [hnot_le]
    change (pavStackAux χ 2 le_rfl).reverse = [Block.singleton 0, Block.singleton 1]
    rw [hstk2, hins]; rfl
  have hnn : ∀ B : Block 2, 0 ≤ χ B := nonconvChi_nonneg hψ lam _
  have hpav0 : pavAlgo χ 0 = posLocalMin ψ₀ 2 y₀ := by
    rw [pavAlgo_eq_chi_of_nonneg χ hnn (by rw [hpav_blocks]; simp : Block.singleton 0 ∈ pavBlocks χ)
      (by simp), hχ0]
  have hpav1 : pavAlgo χ 1 = r₁ := by
    rw [pavAlgo_eq_chi_of_nonneg χ hnn (by rw [hpav_blocks]; simp : Block.singleton 1 ∈ pavBlocks χ)
      (by simp), hχ1]
  let cand1 := dpavPrefixCandidate ψ₀ lam y 1 (by decide)
  have hcand1_0 : cand1 0 = posLocalMin ψ₀ 2 y₀ := by
    dsimp [cand1]
    rw [dpavPrefixCandidate_def, zeroPadCandidate_apply_of_lt _ _ (by decide : (0 : Fin 2).val < 1)]
    change (WithLp.toLp 2 (pavAlgo (p := 1) _)) ⟨0, Nat.zero_lt_one⟩ = _
    change pavAlgo (p := 1) _ 0 = _
    obtain ⟨B1, hB1, _⟩ := pavBlocks_cover
      (nonconvChi ψ₀ (prefixVec lam 1 (by decide)) (prefixVec (fun i ↦ y i) 1 (by decide))) 0
    have hB1_eq : B1 = Block.singleton 0 := Block.ext
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (lt_of_le_of_lt B1.lo_le_hi B1.hi_lt)))
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ B1.hi_lt))
    rw [hB1_eq] at hB1
    have hcast0 : ∀ hle : 1 ≤ 2, Block.castLE hle (Block.singleton 0) = Block.singleton 0 :=
      fun _ ↦ Block.ext (by rw [Block.castLE_lo, Block.singleton_lo, Block.singleton_lo]; rfl)
        (by rw [Block.castLE_hi, Block.singleton_hi, Block.singleton_hi]; rfl)
    rw [pavAlgo_eq_chi_of_nonneg _ (nonconvChi_nonneg hψ _ _) hB1.1 (by simp),
      nonconvChi_prefixVec, hcast0, ← hχ0]
  have hcand1_1 : cand1 1 = 0 := by
    dsimp [cand1]
    rw [dpavPrefixCandidate_def, zeroPadCandidate_apply_of_ge _ _ (by decide : 1 ≤ (1 : Fin 2).val)]
  have hlt_coord1 : scalarProxObj ψ₀ 1 y₁ 0 < scalarProxObj ψ₀ 1 y₁ r₁ := by
    obtain ⟨hmin0, huniq0⟩ := isMinOn_scalarProxObj_zero_of_lt_globalThreshold hψ one_pos hy₁_lt_T
    refine lt_of_le_of_ne (hmin0 hr₁_pos.le) fun heq ↦ ?_
    exact hr₁_pos.ne' (huniq0 r₁ hr₁_pos.le fun z hz ↦ heq.symm.trans_le (hmin0 hz))
  have hcand1_lt_pav : nonconvProxObj ψ₀ lam y cand1 <
      nonconvProxObj ψ₀ lam y (WithLp.toLp 2 (pavAlgo χ)) := by
    rw [nonconvProxObj_eq_sum_scalarProxObj, nonconvProxObj_eq_sum_scalarProxObj,
      Fin.sum_univ_two, Fin.sum_univ_two]
    change scalarProxObj ψ₀ (lam 0) (y 0) (cand1 0) + scalarProxObj ψ₀ (lam 1) (y 1) (cand1 1) <
      scalarProxObj ψ₀ (lam 0) (y 0) (pavAlgo χ 0) + scalarProxObj ψ₀ (lam 1) (y 1) (pavAlgo χ 1)
    rw [hcand1_0, hcand1_1, hpav0, hpav1, hlam1]
    have hy1_eq : y 1 = y₁ := rfl
    rw [hy1_eq]
    linarith
  have hdpav_lt_pav : nonconvProxObj ψ₀ lam y (dpavCone ψ₀ lam y) <
      nonconvProxObj ψ₀ lam y (WithLp.toLp 2 (pavAlgo χ)) :=
    (nonconvProxObj_dpavCone_le_prefixCandidate ψ₀ lam y 1 (by decide)).trans_lt hcand1_lt_pav
  have hpav_not_glob : WithLp.toLp 2 (pavAlgo χ) ∉ globalMinSet ψ₀ lam y := fun hglob ↦
    not_lt_of_ge ((mem_globalMinSet_iff.mp hglob).2 (dpavCone_mem_cone ψ₀ lam y)) hdpav_lt_pav
  exact ⟨y, hy_cone, pavAlgo_nonconvChi_mem_localMinSet hψ hlam_anti hlam_nn hy_cone,
    hpav_not_glob, dpavCone_mem_globalMinSet_dim_two hψ hlam_anti hlam_nn hreg hy_cone,
    hdpav_lt_pav⟩

end DecomposedPAV

end Papers.arxiv_2506_15315
