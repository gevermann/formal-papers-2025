module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Blank, "Inheritance of shadowing
   for dynamical semigroups", arXiv:2501.00834, https://arxiv.org/abs/2501.00834. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00834.SinglePerturbation
public import Mathlib.Data.ZMod.Basic

/-!
# Generator Dependence of Shadowing for Dynamical Semigroups

Formalization of Theorem `t:generators` (Section 3) of Michael Blank,
*Inheritance of shadowing for dynamical semigroups* (`arXiv:2501.00834v1`), establishing:

1. **Positive transfer (`H → generatedSemigroup H`)**: Subdividing a pseudo-trajectory of
   `G = generatedSemigroup H` into finite generator words in `H` transfers `(α, U)`- and
   `(α, L)`-shadowing unconditionally (with closed step sets of `G` when `α ∈ {.single,
   .singleBounded}`), transfers `(α, A)`-shadowing whenever elements of `G` admit uniformly
   bounded-length words in `H`, and transfers **all** `(α, β)`-shadowing properties unconditionally
   on a `MetricSpace` whenever `generatedSemigroup H` is finite (`exists_word_length_le_of_finite`,
   `HasShadowingProp.generatedSemigroup_of_finite`).
2. **Counterexample to unconditional generator equivalence**: On `ZMod 3` with the `0`-`1`
   discrete metric (`CompactSpace`, hence `CompleteSpace`), `{x ↦ x + 1, x ↦ x - 1}` and
   `{x ↦ x + 1}` generate the same finite semigroup `{id, x ↦ x + 1, x ↦ x - 1}`, yet the former
   satisfies `(A, A)`- and `(S, L)`-shadowing while the latter satisfies neither (demonstrating
   that transfer is genuinely one-way `H → generatedSemigroup H` rather than symmetric across
   arbitrary generating sets, even for finite groups with bounded word length `≤ 2`).

## Main declarations

- `HasShadowingProp.generatedSemigroup_of_shadow_uniform`
- `HasShadowingProp.generatedSemigroup_of_shadow_limit`
- `HasShadowingProp.generatedSemigroup_of_shadow_average`
- `exists_word_length_le_of_finite`
- `HasShadowingProp.generatedSemigroup_of_finite`
- `HasShadowingProp.of_subset_of_isMapSemigroup`
- `exists_same_semigroup_generators_not_equiv_shadowing`

## Source correspondence

- Theorem `\ref{t:generators}` and Section 3 (`\label{s:generators}`, lines 425–430 and 443–458).
-/

public section

namespace Papers.arxiv_2501_00834

open Filter Set
open scoped Topology

/-! ### 1. Word evaluation and block time-reparameterizations -/

section WordAndBlock

private def wordLen {X : Type*} (w : ℤ → List (X → X)) (n : ℤ) : ℕ := (w n).length

private def evalRevPrefix {X : Type*} : List (X → X) → X → ℕ → X
  | [], u, _ => u
  | _, u, 0 => u
  | h :: r, u, j + 1 => evalRevPrefix r (h u) j

private lemma evalRevPrefix_zero {X : Type*} (r : List (X → X)) (u : X) :
    evalRevPrefix r u 0 = u := by cases r <;> rfl

private lemma evalRevPrefix_length_eq_foldl {X : Type*} (r : List (X → X)) (u : X) :
    evalRevPrefix r u r.length = r.foldl (fun x h ↦ h x) u := by
  induction r generalizing u with
  | nil => rfl
  | cons h r ih => simpa [evalRevPrefix] using ih (h u)

private lemma evalRevPrefix_reverse_length {X : Type*} (l : List (X → X)) (u : X) :
    evalRevPrefix l.reverse u l.length = (l.foldr (· ∘ ·) id) u := by
  rw [← List.length_reverse (as := l), evalRevPrefix_length_eq_foldl, List.foldl_reverse]
  induction l with
  | nil => rfl
  | cons h l ih => simp [ih]

private lemma evalRevPrefix_step_mem_stepSet {X : Type*} {H : Set (X → X)}
    {r : List (X → X)} (hr : ∀ h ∈ r, h ∈ H) (u : X) {j : ℕ} (hj : j < r.length) :
    evalRevPrefix r u (j + 1) ∈ stepSet H (evalRevPrefix r u j) := by
  induction r generalizing u j with
  | nil => simp at hj
  | cons h r ih =>
    cases j with
    | zero =>
      simp only [evalRevPrefix, evalRevPrefix_zero]
      exact mem_stepSet_iff.mpr ⟨h, hr h List.mem_cons_self, rfl⟩
    | succ j =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
      exact ih (fun g hg ↦ hr g (List.mem_cons_of_mem h hg)) (h u) hj

private lemma evalRevPrefix_last_mem_generatedSemigroup {X : Type*} {H : Set (X → X)}
    {r : List (X → X)} (hr : ∀ h ∈ r, h ∈ H) (u : X) {k : ℕ} (hk : k < r.length)
    {h : X → X} (hh : h ∈ H) :
    ∃ g ∈ generatedSemigroup H, g u = h (evalRevPrefix r u k) := by
  induction r generalizing u k with
  | nil => simp at hk
  | cons f r ih =>
    cases k with
    | zero => exact ⟨h, subset_generatedSemigroup H hh, by rw [evalRevPrefix_zero]⟩
    | succ k =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
      rcases ih (fun g hg ↦ hr g (List.mem_cons_of_mem f hg)) (f u) hk with ⟨g, hg, hgu⟩
      exact ⟨g ∘ f, comp_mem_generatedSemigroup hg
        (subset_generatedSemigroup H (hr f List.mem_cons_self)), by simpa [evalRevPrefix] using hgu⟩

private def blockTimePos (len : ℤ → ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => blockTimePos len n + (len n : ℤ)

private def blockTimeNeg (len : ℤ → ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => blockTimeNeg len n - (len (Int.negSucc n) : ℤ)

private def blockTime (len : ℤ → ℕ) : ℤ → ℤ
  | Int.ofNat n => blockTimePos len n
  | Int.negSucc n => blockTimeNeg len (n + 1)

private lemma blockTime_zero (len : ℤ → ℕ) : blockTime len 0 = 0 := rfl

private lemma blockTime_add_one (len : ℤ → ℕ) (n : ℤ) :
    blockTime len (n + 1) = blockTime len n + (len n : ℤ) := by
  cases n with
  | ofNat m => rfl
  | negSucc m =>
    cases m with
    | zero =>
      change blockTimePos len 0 = blockTimeNeg len 1 + (len (Int.negSucc 0) : ℤ)
      simp [blockTimePos, blockTimeNeg]
    | succ m =>
      rw [show (Int.negSucc (m + 1) : ℤ) + 1 = Int.negSucc m by omega]
      change blockTimeNeg len (m + 1) = blockTimeNeg len (m + 2) + (len (Int.negSucc (m + 1)) : ℤ)
      simp only [blockTimeNeg]; omega

private lemma blockTime_strictMono {len : ℤ → ℕ} (hlen : ∀ n : ℤ, 1 ≤ len n) :
    StrictMono (blockTime len) :=
  strictMono_int_of_lt_succ fun n ↦ by
    rw [blockTime_add_one]; have h1 : (1 : ℤ) ≤ (len n : ℤ) := Int.ofNat_le.mpr (hlen n); omega

private lemma natCast_le_blockTime {len : ℤ → ℕ} (hlen : ∀ n : ℤ, 1 ≤ len n) (n : ℕ) :
    (n : ℤ) ≤ blockTime len n := by
  induction n with
  | zero => simp [blockTime_zero]
  | succ n ih =>
    have h1 : (1 : ℤ) ≤ (len n : ℤ) := Int.ofNat_le.mpr (hlen n)
    have hstep := blockTime_add_one len n; push_cast at hstep ⊢; omega

private lemma blockTime_neg_le_neg_natCast {len : ℤ → ℕ} (hlen : ∀ n : ℤ, 1 ≤ len n) (n : ℕ) :
    blockTime len (-(n : ℤ)) ≤ -(n : ℤ) := by
  induction n with
  | zero => simp [blockTime_zero]
  | succ n ih =>
    have hstep := blockTime_add_one len (-((n + 1 : ℕ) : ℤ))
    rw [show (-((n + 1 : ℕ) : ℤ)) + 1 = -(n : ℤ) by push_cast; ring] at hstep
    have h1 : (1 : ℤ) ≤ (len (-((n + 1 : ℕ) : ℤ)) : ℤ) := Int.ofNat_le.mpr (hlen _)
    have hcast : -((n + 1 : ℕ) : ℤ) = -((n : ℤ) + 1) := by push_cast; ring
    omega

private lemma blockTime_le_mul_of_le {len : ℤ → ℕ} {M : ℕ} (hM : ∀ n : ℤ, len n ≤ M) (n : ℕ) :
    blockTime len n ≤ (M : ℤ) * n := by
  induction n with
  | zero => simp [blockTime_zero]
  | succ n ih =>
    have hm : (len n : ℤ) ≤ M := Int.ofNat_le.mpr (hM n)
    have hstep := blockTime_add_one len n; push_cast at hstep ⊢; nlinarith

private lemma neg_mul_le_blockTime_neg {len : ℤ → ℕ} {M : ℕ} (hM : ∀ n : ℤ, len n ≤ M) (n : ℕ) :
    -((M : ℤ) * n) ≤ blockTime len (-(n : ℤ)) := by
  induction n with
  | zero => simp [blockTime_zero]
  | succ n ih =>
    have hstep := blockTime_add_one len (-((n + 1 : ℕ) : ℤ))
    rw [show (-((n + 1 : ℕ) : ℤ)) + 1 = -(n : ℤ) by push_cast; ring] at hstep
    have hm : (len (-((n + 1 : ℕ) : ℤ)) : ℤ) ≤ M := Int.ofNat_le.mpr (hM _)
    have hcast : -((n + 1 : ℕ) : ℤ) = -((n : ℤ) + 1) := by push_cast; ring
    have hmul : -((M : ℤ) * ((n + 1 : ℕ) : ℤ)) = -((M : ℤ) * (n : ℤ)) - (M : ℤ) := by
      push_cast; ring
    omega

private lemma tendsto_blockTime_nat_toNat_atTop {len : ℤ → ℕ} (hlen : ∀ n : ℤ, 1 ≤ len n) :
    Tendsto (fun n : ℕ ↦ (blockTime len n).toNat) atTop atTop :=
  tendsto_atTop.mpr fun B ↦
    ((tendsto_atTop.mp (tendsto_atTop_mono (natCast_le_blockTime hlen) tendsto_natCast_atTop_atTop))
      (B : ℤ)).mono fun _ hn ↦ by omega

private lemma tendsto_neg_blockTime_neg_atTop {len : ℤ → ℕ} (hlen : ∀ n : ℤ, 1 ≤ len n) :
    Tendsto (fun n : ℕ ↦ (-blockTime len (-(n : ℤ))).toNat) atTop atTop :=
  tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨B, fun n hn ↦ by
    have h1 := blockTime_neg_le_neg_natCast hlen n; omega⟩

private lemma existsUnique_blockIndex {len : ℤ → ℕ} (hlen : ∀ n : ℤ, 1 ≤ len n) (k : ℤ) :
    ∃! n : ℤ, blockTime len n ≤ k ∧ k < blockTime len (n + 1) := by
  let N : ℕ := k.natAbs + 1
  let S : Finset ℤ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n ↦ blockTime len n ≤ k)
  have hlow : blockTime len (-(N : ℤ)) ≤ k := (blockTime_neg_le_neg_natCast hlen N).trans (by omega)
  have hhigh : k < blockTime len N := lt_of_lt_of_le (by omega) (natCast_le_blockTime hlen N)
  have hSne : S.Nonempty := ⟨-(N : ℤ), Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hlow⟩⟩
  rcases Finset.mem_filter.mp (Finset.max'_mem S hSne) with ⟨hnIcc, hnk⟩
  rcases Finset.mem_Icc.mp hnIcc with ⟨hnlo, hnhi⟩
  generalize hn_def : S.max' hSne = n at hnlo hnhi hnk
  have hneN : n ≠ N := fun h ↦ by subst h; omega
  have hlt : k < blockTime len (n + 1) := by
    by_contra hle; push Not at hle
    have hmax := Finset.le_max' S (n + 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩)
    rw [hn_def] at hmax; omega
  refine ⟨n, ⟨hnk, hlt⟩, fun m ⟨hmk, hmlt⟩ ↦ ?_⟩
  have hm1 : m ≤ n := by
    by_contra hge; push Not at hge
    have hle := (blockTime_strictMono hlen).monotone (show n + 1 ≤ m by omega); omega
  have hn1 : n ≤ m := by
    by_contra hge; push Not at hge
    have hle := (blockTime_strictMono hlen).monotone (show m + 1 ≤ n by omega); omega
  omega

private noncomputable def blockIndex {len : ℤ → ℕ} (hlen : ∀ n : ℤ, 1 ≤ len n) (k : ℤ) : ℤ :=
  (existsUnique_blockIndex hlen k).choose

private lemma blockIndex_spec {len : ℤ → ℕ} (hlen : ∀ n : ℤ, 1 ≤ len n) (k : ℤ) :
    blockTime len (blockIndex hlen k) ≤ k ∧ k < blockTime len (blockIndex hlen k + 1) :=
  (existsUnique_blockIndex hlen k).choose_spec.1

private lemma blockIndex_eq_of_mem {len : ℤ → ℕ} (hlen : ∀ n : ℤ, 1 ≤ len n) {n k : ℤ}
    (hlo : blockTime len n ≤ k) (hhi : k < blockTime len (n + 1)) :
    blockIndex hlen k = n :=
  ((existsUnique_blockIndex hlen k).choose_spec.2 n ⟨hlo, hhi⟩).symm

end WordAndBlock

/-! ### 2. Subdividing pseudo-trajectories along generator words -/

section Subdivide

private lemma choose_word_approx_with {X : Type*} [PseudoMetricSpace X] {H : Set (X → X)}
    (hH : H.Nonempty) {P : List (X → X) → Prop}
    (hP : ∀ g ∈ generatedSemigroup H, ∃ l : List (X → X),
      l ≠ [] ∧ P l ∧ (∀ h ∈ l, h ∈ H) ∧ l.foldr (· ∘ ·) id = g)
    (x y : X) {η : ℝ} (hη : 0 < η) :
    ∃ l : List (X → X), l ≠ [] ∧ P l ∧ (∀ h ∈ l, h ∈ H) ∧
      ((y ∈ stepSet (generatedSemigroup H) x ∧ (l.foldr (· ∘ ·) id) x = y) ∨
        (y ∉ stepSet (generatedSemigroup H) x ∧
          dist ((l.foldr (· ∘ ·) id) x) y ≤ stepGap (generatedSemigroup H) x y + η)) := by
  by_cases hmem : y ∈ stepSet (generatedSemigroup H) x
  · rcases mem_stepSet_iff.mp hmem with ⟨g, hg, hgx⟩
    rcases hP g hg with ⟨l, hl, hPl, hlH, rfl⟩
    exact ⟨l, hl, hPl, hlH, Or.inl ⟨hmem, hgx⟩⟩
  · have hG : (generatedSemigroup H).Nonempty := hH.mono (subset_generatedSemigroup H)
    have hinf : Metric.infDist y (stepSet (generatedSemigroup H) x) <
        stepGap (generatedSemigroup H) x y + η := by rw [← stepGap_eq_infDist]; linarith
    rcases (Metric.infDist_lt_iff (stepSet_nonempty hG x)).mp hinf with ⟨z, hz, hdist⟩
    rcases mem_stepSet_iff.mp hz with ⟨g, hg, rfl⟩
    rcases hP g hg with ⟨l, hl, hPl, hlH, rfl⟩
    rw [dist_comm] at hdist; exact ⟨l, hl, hPl, hlH, Or.inr ⟨hmem, hdist.le⟩⟩

private noncomputable def subdivideSeq {X : Type*} (w : ℤ → List (X → X))
    (hw : ∀ n : ℤ, 1 ≤ wordLen w n) (y : ℤ → X) (k : ℤ) : X :=
  let n := blockIndex hw k
  evalRevPrefix (w n).reverse (y n) (k - blockTime (wordLen w) n).toNat

private lemma subdivideSeq_at_blockTime {X : Type*} (w : ℤ → List (X → X))
    (hw : ∀ n : ℤ, 1 ≤ wordLen w n) (y : ℤ → X) (n : ℤ) :
    subdivideSeq w hw y (blockTime (wordLen w) n) = y n := by
  have hhi : blockTime (wordLen w) n < blockTime (wordLen w) (n + 1) :=
    (blockTime_strictMono hw) (lt_add_one n)
  simp [subdivideSeq, blockIndex_eq_of_mem hw le_rfl hhi, evalRevPrefix_zero]

private lemma subdivideSeq_in_block {X : Type*} (w : ℤ → List (X → X))
    (hw : ∀ n : ℤ, 1 ≤ wordLen w n) (y : ℤ → X) (n : ℤ) {j : ℕ} (hj : j < (w n).length) :
    subdivideSeq w hw y (blockTime (wordLen w) n + j) = evalRevPrefix (w n).reverse (y n) j := by
  have hhi : blockTime (wordLen w) n + j < blockTime (wordLen w) (n + 1) := by
    rw [blockTime_add_one]; dsimp [wordLen]; omega
  simp [subdivideSeq, blockIndex_eq_of_mem hw (by omega) hhi]

private lemma subdivideSeq_interior_stepGap_zero {X : Type*} [PseudoMetricSpace X]
    {H : Set (X → X)} (w : ℤ → List (X → X)) (hw : ∀ n : ℤ, 1 ≤ wordLen w n)
    (hwH : ∀ n : ℤ, ∀ h ∈ w n, h ∈ H) (y : ℤ → X) (n : ℤ) {j : ℕ}
    (hj : j + 1 < (w n).length) :
    stepGap H (subdivideSeq w hw y (blockTime (wordLen w) n + j))
      (subdivideSeq w hw y (blockTime (wordLen w) n + j + 1)) = 0 := by
  have hshift : blockTime (wordLen w) n + (j : ℤ) + 1 =
      blockTime (wordLen w) n + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hshift, subdivideSeq_in_block w hw y n (Nat.lt_of_succ_lt hj),
    subdivideSeq_in_block w hw y n hj]
  exact stepGap_eq_zero_of_mem_stepSet (evalRevPrefix_step_mem_stepSet
    (fun h hh ↦ hwH n h (List.mem_reverse.mp hh)) (y n) (by rw [List.length_reverse]; omega))

private lemma subdivideSeq_boundary_gap_ge {X : Type*} [PseudoMetricSpace X]
    {H : Set (X → X)} (hH : H.Nonempty) (w : ℤ → List (X → X)) (hw : ∀ n : ℤ, 1 ≤ wordLen w n)
    (hwH : ∀ n : ℤ, ∀ h ∈ w n, h ∈ H) (y : ℤ → X) (n : ℤ) :
    stepGap (generatedSemigroup H) (y n) (y (n + 1)) ≤
      stepGap H (subdivideSeq w hw y (blockTime (wordLen w) (n + 1) - 1))
        (subdivideSeq w hw y (blockTime (wordLen w) (n + 1))) := by
  rw [le_stepGap_iff hH]; intro h hh
  have hm : 1 ≤ (w n).length := hw n
  have hprev : blockTime (wordLen w) (n + 1) - 1 =
      blockTime (wordLen w) n + (((w n).length - 1 : ℕ) : ℤ) := by
    rw [blockTime_add_one]; dsimp [wordLen]; omega
  rw [hprev, subdivideSeq_in_block w hw y n (by omega), subdivideSeq_at_blockTime]
  have hk : (w n).length - 1 < (w n).reverse.length := by rw [List.length_reverse]; omega
  rcases evalRevPrefix_last_mem_generatedSemigroup
    (fun g hg ↦ hwH n g (List.mem_reverse.mp hg)) (y n) hk hh with ⟨g, hg, hgu⟩
  rw [← hgu]; exact stepGap_le_dist hg (y n) (y (n + 1))

private lemma subdivideSeq_boundary_gap_le {X : Type*} [PseudoMetricSpace X]
    {H : Set (X → X)} (w : ℤ → List (X → X)) (hw : ∀ n : ℤ, 1 ≤ wordLen w n)
    (hwH : ∀ n : ℤ, ∀ h ∈ w n, h ∈ H) (y : ℤ → X) (n : ℤ) :
    stepGap H (subdivideSeq w hw y (blockTime (wordLen w) (n + 1) - 1))
      (subdivideSeq w hw y (blockTime (wordLen w) (n + 1))) ≤
        dist (((w n).foldr (· ∘ ·) id) (y n)) (y (n + 1)) := by
  have hm : 1 ≤ (w n).length := hw n
  have hprev : blockTime (wordLen w) (n + 1) - 1 =
      blockTime (wordLen w) n + (((w n).length - 1 : ℕ) : ℤ) := by
    rw [blockTime_add_one]; dsimp [wordLen]; omega
  rw [hprev, subdivideSeq_in_block w hw y n (by omega), subdivideSeq_at_blockTime]
  have hk : (w n).length - 1 < (w n).reverse.length := by rw [List.length_reverse]; omega
  rcases mem_stepSet_iff.mp (evalRevPrefix_step_mem_stepSet
    (fun g hg ↦ hwH n g (List.mem_reverse.mp hg)) (y n) hk) with ⟨hlast, hhlast, hlast_eq⟩
  rw [show (w n).length - 1 + 1 = (w n).length by omega, evalRevPrefix_reverse_length] at hlast_eq
  rw [← hlast_eq]; exact stepGap_le_dist hhlast _ _

private lemma lift_trajectory_from_subdivide {X : Type*} {H : Set (X → X)}
    {len : ℤ → ℕ} (hlen : ∀ n : ℤ, 1 ≤ len n) {x : ℤ → X} (hx : IsTrajectory H x) :
    IsTrajectory (generatedSemigroup H) (fun n : ℤ ↦ x (blockTime len n)) := by
  rw [isTrajectory_iff]; intro n
  have hstep : ∀ (m : ℕ) (k : ℤ), 1 ≤ m → x (k + m) ∈ stepSet (generatedSemigroup H) (x k) := by
    intro m; induction m with
    | zero => intro _ hm; omega
    | succ m ih =>
      intro k _
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
      · simpa using stepSet_mono (subset_generatedSemigroup H) (x k) (isTrajectory_iff.mp hx k)
      · rcases mem_stepSet_iff.mp (ih k hmpos) with ⟨g₁, hg₁, hg₁x⟩
        rcases mem_stepSet_iff.mp (isTrajectory_iff.mp hx (k + m)) with ⟨h, hhH, hhx⟩
        rw [show k + ((m + 1 : ℕ) : ℤ) = k + (m : ℤ) + 1 by push_cast; ring]
        exact mem_stepSet_iff.mpr ⟨h ∘ g₁,
          comp_mem_generatedSemigroup (subset_generatedSemigroup H hhH) hg₁, by simp [hg₁x, hhx]⟩
  rw [blockTime_add_one]; exact hstep (len n) (blockTime len n) (hlen n)

private lemma subdivideSeq_not_boundary_stepGap_zero {X : Type*} [PseudoMetricSpace X]
    {H : Set (X → X)} (w : ℤ → List (X → X)) (hw : ∀ n : ℤ, 1 ≤ wordLen w n)
    (hwH : ∀ n : ℤ, ∀ h ∈ w n, h ∈ H) (y : ℤ → X) (k : ℤ)
    (hnb : ∀ n : ℤ, k ≠ blockTime (wordLen w) (n + 1) - 1) :
    stepGap H (subdivideSeq w hw y k) (subdivideSeq w hw y (k + 1)) = 0 := by
  let n := blockIndex hw k
  rcases blockIndex_spec hw k with ⟨hlo, hhi⟩
  let j := (k - blockTime (wordLen w) n).toNat
  have hkj : k = blockTime (wordLen w) n + j := by
    have hcast : (j : ℤ) = k - blockTime (wordLen w) n := Int.toNat_of_nonneg (sub_nonneg.mpr hlo)
    omega
  have hjlt : j < (w n).length := by
    have hhi' : k < blockTime (wordLen w) n + ((w n).length : ℤ) := by
      simpa [blockTime_add_one, wordLen] using hhi
    omega
  have hj1lt : j + 1 < (w n).length := by
    by_contra hge; apply hnb n
    rw [hkj, show j = (w n).length - 1 by omega, blockTime_add_one]; dsimp [wordLen]; omega
  rw [hkj]; exact subdivideSeq_interior_stepGap_zero w hw hwH y n hj1lt

private lemma window_sum_subdivide_le {X : Type*} [PseudoMetricSpace X] {H : Set (X → X)}
    (w : ℤ → List (X → X)) (hw : ∀ n : ℤ, 1 ≤ wordLen w n)
    (hwH : ∀ n : ℤ, ∀ h ∈ w n, h ∈ H) (y : ℤ → X)
    {B : ℝ} (hbdry : ∀ n : ℤ,
      stepGap H (subdivideSeq w hw y (blockTime (wordLen w) (n + 1) - 1))
        (subdivideSeq w hw y (blockTime (wordLen w) (n + 1))) ≤ B)
    (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      stepGap H (subdivideSeq w hw y k) (subdivideSeq w hw y (k + 1)) ≤
    (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      stepGap H (subdivideSeq w hw y (blockTime (wordLen w) (n + 1) - 1))
        (subdivideSeq w hw y (blockTime (wordLen w) (n + 1)))) + B := by
  let gap := fun k : ℤ ↦ stepGap H (subdivideSeq w hw y k) (subdivideSeq w hw y (k + 1))
  let f : ℤ → ℤ := fun n ↦ blockTime (wordLen w) (n + 1) - 1
  have hf_inj : Function.Injective f := fun n₁ n₂ h ↦ by
    dsimp [f] at h
    have h1 : blockTime (wordLen w) (n₁ + 1) = blockTime (wordLen w) (n₂ + 1) := by omega
    exact add_right_cancel ((blockTime_strictMono hw).injective h1)
  let S₀ : Finset ℤ := Finset.Icc (-(N : ℤ) - 1) (N : ℤ)
  have hsub : (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun k ↦ gap k ≠ 0) ⊆ S₀.image f := by
    intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkIcc, hne⟩
    have hex : ∃ n : ℤ, k = f n := by
      by_contra hall; push Not at hall
      exact hne (subdivideSeq_not_boundary_stepGap_zero w hw hwH y k hall)
    rcases hex with ⟨n, rfl⟩
    refine Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · simp only [Finset.mem_Icc] at hkIcc; by_contra hlt; push Not at hlt
      have htle : blockTime (wordLen w) (n + 1) ≤ -((N + 1 : ℕ) : ℤ) :=
        ((blockTime_strictMono hw).monotone (by push_cast; omega)).trans
          (blockTime_neg_le_neg_natCast hw (N + 1))
      dsimp [f] at hkIcc; push_cast at htle; omega
    · simp only [Finset.mem_Icc] at hkIcc; by_contra hgt; push Not at hgt
      have htle : (N : ℤ) + 2 ≤ blockTime (wordLen w) (n + 1) := by
        have h1 := (natCast_le_blockTime hw (N + 2)).trans
          ((blockTime_strictMono hw).monotone (show ((N + 2 : ℕ) : ℤ) ≤ n + 1 by omega))
        push_cast at h1; exact h1
      dsimp [f] at hkIcc; omega
  have hsum_le : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), gap k ≤ ∑ n ∈ S₀, gap (f n) := by
    rw [← Finset.sum_filter_ne_zero]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ stepGap_nonneg _ _ _)).trans_eq
      (Finset.sum_image hf_inj.injOn)
  have hS₀_eq : S₀ = insert (-(N : ℤ) - 1) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
    ext x; simp only [S₀, Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hS₀_eq, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at hsum_le
  have hb := hbdry (-(N : ℤ) - 1); rw [show -(N : ℤ) - 1 + 1 = -(N : ℤ) by ring] at hb
  dsimp [gap, f] at hsum_le ⊢; simp only [sub_add_cancel] at hsum_le; linarith

private lemma subdivideSeq_isPseudoTrajectory_of_words {X : Type*} [PseudoMetricSpace X]
    {H : Set (X → X)} (hH : H.Nonempty) {α : PseudoType}
    (hcl : α = .single ∨ α = .singleBounded → ∀ x, IsClosed (stepSet (generatedSemigroup H) x))
    (w : ℤ → List (X → X)) (hw : ∀ n : ℤ, 1 ≤ wordLen w n)
    (hwH : ∀ n : ℤ, ∀ h ∈ w n, h ∈ H)
    {ε εH : ℝ} (hε : 0 < ε) (hε_le : ε + εH / 2 ≤ εH)
    {y : ℤ → X} (hy : IsPseudoTrajectory (generatedSemigroup H) α ε y)
    (happrox : ∀ n : ℤ,
      (y (n + 1) ∈ stepSet (generatedSemigroup H) (y n) ∧
        ((w n).foldr (· ∘ ·) id) (y n) = y (n + 1)) ∨
      (y (n + 1) ∉ stepSet (generatedSemigroup H) (y n) ∧
        dist (((w n).foldr (· ∘ ·) id) (y n)) (y (n + 1)) ≤
          stepGap (generatedSemigroup H) (y n) (y (n + 1)) + εH / 2)) :
    IsPseudoTrajectory H α εH (subdivideSeq w hw y) := by
  have hG : (generatedSemigroup H).Nonempty := hH.mono (subset_generatedSemigroup H)
  have hbdry_le : ∀ n : ℤ,
      stepGap H (subdivideSeq w hw y (blockTime (wordLen w) (n + 1) - 1))
        (subdivideSeq w hw y (blockTime (wordLen w) (n + 1))) ≤
        stepGap (generatedSemigroup H) (y n) (y (n + 1)) + εH / 2 := fun n ↦
    (subdivideSeq_boundary_gap_le w hw hwH y n).trans (by
      rcases happrox n with ⟨_, heq⟩ | ⟨_, hle⟩
      · rw [heq, dist_self]; linarith [stepGap_nonneg (generatedSemigroup H) (y n) (y (n + 1))]
      · exact hle)
  have hsingle_set : (∀ x, IsClosed (stepSet (generatedSemigroup H) x)) →
      ∀ t₀ : ℤ, perturbationSet (generatedSemigroup H) y = {t₀} →
      perturbationSet H (subdivideSeq w hw y) = {blockTime (wordLen w) (t₀ + 1) - 1} := by
    intro hcl' t₀ ht₀; ext k; simp only [mem_perturbationSet_iff, mem_singleton_iff]
    refine ⟨fun hpos ↦ ?_, ?_⟩
    · by_contra hne
      have hzero : stepGap H (subdivideSeq w hw y k) (subdivideSeq w hw y (k + 1)) = 0 := by
        by_cases hbd : ∃ n : ℤ, k = blockTime (wordLen w) (n + 1) - 1
        · rcases hbd with ⟨n, rfl⟩
          have hG0 : stepGap (generatedSemigroup H) (y n) (y (n + 1)) = 0 :=
            notMem_perturbationSet_iff.mp (by simp [ht₀, show n ≠ t₀ from fun h ↦ hne (by rw [h])])
          have hmem := mem_stepSet_of_stepGap_eq_zero hG (hcl' (y n)) hG0
          rw [show blockTime (wordLen w) (n + 1) - 1 + 1 = blockTime (wordLen w) (n + 1) by omega]
          refine le_antisymm ((subdivideSeq_boundary_gap_le w hw hwH y n).trans ?_)
            (stepGap_nonneg _ _ _)
          rcases happrox n with ⟨_, heq⟩ | ⟨hnotmem, _⟩
          · rw [heq, dist_self]
          · exact absurd hmem hnotmem
        · push Not at hbd; exact subdivideSeq_not_boundary_stepGap_zero w hw hwH y k hbd
      linarith
    · rintro rfl
      rw [show blockTime (wordLen w) (t₀ + 1) - 1 + 1 = blockTime (wordLen w) (t₀ + 1) by omega]
      exact (mem_perturbationSet_iff.mp (by simp [ht₀])).trans_le
        (subdivideSeq_boundary_gap_ge hH w hw hwH y t₀)
  cases α with
  | uniform =>
    rw [isPseudoTrajectory_uniform_iff] at hy ⊢; intro k
    by_cases hbd : ∃ n : ℤ, k = blockTime (wordLen w) (n + 1) - 1
    · rcases hbd with ⟨n, rfl⟩
      rw [show blockTime (wordLen w) (n + 1) - 1 + 1 = blockTime (wordLen w) (n + 1) by omega]
      linarith [hbdry_le n, hy n]
    · push Not at hbd; rw [subdivideSeq_not_boundary_stepGap_zero w hw hwH y k hbd]; linarith
  | average =>
    rw [isPseudoTrajectory_average_iff, hasBoundedGaps_iff] at hy ⊢
    rcases hy with ⟨⟨B, hB0, hB⟩, hces⟩
    refine ⟨⟨B + εH / 2, by linarith, fun k ↦ ?_⟩, ?_⟩
    · by_cases hbd : ∃ n : ℤ, k = blockTime (wordLen w) (n + 1) - 1
      · rcases hbd with ⟨n, rfl⟩
        rw [show blockTime (wordLen w) (n + 1) - 1 + 1 = blockTime (wordLen w) (n + 1) by omega]
        linarith [hbdry_le n, hB n]
      · push Not at hbd; rw [subdivideSeq_not_boundary_stepGap_zero w hw hwH y k hbd]; linarith
    · rw [hasCesaroLimsupLe_iff_forall_gt (fun _ ↦ stepGap_nonneg _ _ _)]
      intro c' hc'; let η : ℝ := (c' - εH) / 2; have hη : 0 < η := by dsimp [η]; linarith
      have hG_shifted : HasCesaroLimsupLe
          (fun n ↦ stepGap (generatedSemigroup H) (y n) (y (n + 1)) + εH / 2) (ε + εH / 2) := by
        simpa using hces.add (fun _ ↦ stepGap_nonneg _ _ _) (fun _ ↦ by linarith)
          (hasCesaroLimsupLe_of_forall_le (fun _ ↦ by linarith) (fun _ ↦ le_rfl))
      have hev1 := hG_shifted.eventually_le_of_gt (by linarith : ε + εH / 2 < εH + η)
      have hlim0 : Tendsto (fun N : ℕ ↦ (B + εH / 2) / (2 * (N : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1
          ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop zero_lt_two))
      have hev2 : ∀ᶠ N : ℕ in atTop, (B + εH / 2) / (2 * (N : ℝ) + 1) ≤ η :=
        ((tendsto_order.mp hlim0).2 η hη).mono fun _ h ↦ h.le
      refine (hev1.and hev2).mono fun N ⟨h1, h2⟩ ↦ ?_
      have hsum := window_sum_subdivide_le w hw hwH y (B := B + εH / 2)
        (fun n ↦ by linarith [hbdry_le n, hB n]) N
      have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
      calc twoSidedWindowAvg (fun k ↦ stepGap H (subdivideSeq w hw y k)
              (subdivideSeq w hw y (k + 1))) N
          ≤ ((∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              stepGap H (subdivideSeq w hw y (blockTime (wordLen w) (n + 1) - 1))
                (subdivideSeq w hw y (blockTime (wordLen w) (n + 1)))) + (B + εH / 2)) /
              (2 * (N : ℝ) + 1) :=
            (twoSidedWindowAvg_def _ N).trans_le (div_le_div_of_nonneg_right hsum hpos.le)
        _ ≤ ((∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              (stepGap (generatedSemigroup H) (y n) (y (n + 1)) + εH / 2)) + (B + εH / 2)) /
              (2 * (N : ℝ) + 1) := div_le_div_of_nonneg_right
                (add_le_add_left (Finset.sum_le_sum fun n _ ↦ hbdry_le n) (B + εH / 2)) hpos.le
        _ = twoSidedWindowAvg
              (fun n ↦ stepGap (generatedSemigroup H) (y n) (y (n + 1)) + εH / 2) N +
              (B + εH / 2) / (2 * (N : ℝ) + 1) := by rw [add_div, twoSidedWindowAvg_def]
        _ ≤ c' := by dsimp [η] at *; linarith
  | single =>
    rcases isPseudoTrajectory_single_iff.mp hy with ⟨t₀, ht₀⟩
    exact isPseudoTrajectory_single_iff.mpr ⟨_, hsingle_set (hcl (Or.inl rfl)) t₀ ht₀⟩
  | singleBounded =>
    rcases isPseudoTrajectory_singleBounded_iff.mp hy with ⟨t₀, ht₀, hgap⟩
    refine isPseudoTrajectory_singleBounded_iff.mpr ⟨_, hsingle_set (hcl (Or.inr rfl)) t₀ ht₀, ?_⟩
    rw [show blockTime (wordLen w) (t₀ + 1) - 1 + 1 = blockTime (wordLen w) (t₀ + 1) by omega]
    linarith [hbdry_le t₀]

end Subdivide

/-! ### 3. Inheritance of shadowing from generators to the generated semigroup -/

section GeneratorTransfer

/-- The semigroup generated by the empty set of self-maps is empty. -/
@[simp] theorem generatedSemigroup_empty {X : Type*} :
    generatedSemigroup (∅ : Set (X → X)) = ∅ := by
  ext g; simp only [mem_generatedSemigroup_iff, mem_empty_iff_false, iff_false]
  rintro ⟨_ | ⟨h, _⟩, hne, hmem, _⟩
  · exact hne rfl
  · exact hmem h List.mem_cons_self

private lemma all_words_trivial {X : Type*} {H : Set (X → X)} :
    ∀ g ∈ generatedSemigroup H, ∃ l : List (X → X),
      l ≠ [] ∧ True ∧ (∀ h ∈ l, h ∈ H) ∧ l.foldr (· ∘ ·) id = g := fun g hg ↦ by
  rcases mem_generatedSemigroup_iff.mp hg with ⟨l, hl, hlH, hfold⟩
  exact ⟨l, hl, trivial, hlH, hfold⟩

variable {X : Type*} [PseudoMetricSpace X]

private lemma exists_subdivided_shadow {H : Set (X → X)} (hHne : H.Nonempty) {α : PseudoType}
    {β : ShadowType}
    (hcl : α = .single ∨ α = .singleBounded → ∀ x, IsClosed (stepSet (generatedSemigroup H) x))
    {P : List (X → X) → Prop}
    (hP : ∀ g ∈ generatedSemigroup H, ∃ l : List (X → X),
      l ≠ [] ∧ P l ∧ (∀ h ∈ l, h ∈ H) ∧ l.foldr (· ∘ ·) id = g)
    {δH εH : ℝ}
    (hshadH : ∀ x, IsPseudoTrajectory H α εH x → ∃ x', IsTrajectory H x' ∧ Shadows β δH x' x)
    (hεH : 0 < εH) {y : ℤ → X} (hy : IsPseudoTrajectory (generatedSemigroup H) α (εH / 2) y) :
    ∃ (w : ℤ → List (X → X)) (hw : ∀ n : ℤ, 1 ≤ wordLen w n) (x' : ℤ → X),
      (∀ n : ℤ, P (w n)) ∧
      IsTrajectory (generatedSemigroup H) (fun n : ℤ ↦ x' (blockTime (wordLen w) n)) ∧
      Shadows β δH x' (subdivideSeq w hw y) := by
  choose w hw_ne hwP hwH happrox using
    fun n : ℤ ↦ choose_word_approx_with hHne hP (y n) (y (n + 1)) (half_pos hεH)
  have hw : ∀ n : ℤ, 1 ≤ wordLen w n := fun n ↦ List.length_pos_of_ne_nil (hw_ne n)
  have hy_sub := subdivideSeq_isPseudoTrajectory_of_words hHne hcl w hw hwH
    (half_pos hεH) (by linarith) hy happrox
  rcases hshadH (subdivideSeq w hw y) hy_sub with ⟨x', hx', hshad⟩
  exact ⟨w, hw, x', hwP, lift_trajectory_from_subdivide hw hx', hshad⟩

/-- Positive `(α, U)`-direction of Theorem `t:generators`: if a generating set `H` has
`(α, U)`-shadowing (and step sets of `generatedSemigroup H` are closed when `α ∈ {.single,
.singleBounded}`), then `generatedSemigroup H` also has `(α, U)`-shadowing. -/
theorem HasShadowingProp.generatedSemigroup_of_shadow_uniform {H : Set (X → X)} {α : PseudoType}
    (hcl : α = .single ∨ α = .singleBounded → ∀ x, IsClosed (stepSet (generatedSemigroup H) x))
    (hH : HasShadowingProp H α .uniform) :
    HasShadowingProp (generatedSemigroup H) α .uniform := by
  rcases H.eq_empty_or_nonempty with rfl | hHne
  · rwa [generatedSemigroup_empty]
  · rw [hasShadowingProp_iff] at hH ⊢
    intro δ hδ; rcases hH δ hδ with ⟨εH, hεH, hshadH⟩
    refine ⟨εH / 2, half_pos hεH, fun y hy ↦ ?_⟩
    rcases exists_subdivided_shadow hHne hcl all_words_trivial hshadH hεH hy with
      ⟨w, hw, x', _, hx_traj, hdist⟩
    refine ⟨fun n : ℤ ↦ x' (blockTime (wordLen w) n), hx_traj, shadows_uniform_iff.mpr fun n ↦ ?_⟩
    simpa only [subdivideSeq_at_blockTime] using
      shadows_uniform_iff.mp hdist (blockTime (wordLen w) n)

/-- Positive `(α, L)`-direction of Theorem `t:generators`: if a generating set `H` has
`(α, L)`-shadowing (and step sets of `generatedSemigroup H` are closed when `α ∈ {.single,
.singleBounded}`), then `generatedSemigroup H` also has `(α, L)`-shadowing. -/
theorem HasShadowingProp.generatedSemigroup_of_shadow_limit {H : Set (X → X)} {α : PseudoType}
    (hcl : α = .single ∨ α = .singleBounded → ∀ x, IsClosed (stepSet (generatedSemigroup H) x))
    (hH : HasShadowingProp H α .limit) :
    HasShadowingProp (generatedSemigroup H) α .limit := by
  rcases H.eq_empty_or_nonempty with rfl | hHne
  · rwa [generatedSemigroup_empty]
  · rw [hasShadowingProp_iff] at hH ⊢
    intro δ hδ; rcases hH δ hδ with ⟨εH, hεH, hshadH⟩
    refine ⟨εH / 2, half_pos hεH, fun y hy ↦ ?_⟩
    rcases exists_subdivided_shadow hHne hcl all_words_trivial hshadH hεH hy with
      ⟨w, hw, x', _, hx_traj, hlim⟩
    rcases shadows_limit_iff.mp hlim with ⟨hlim1, hlim2⟩
    refine ⟨fun n : ℤ ↦ x' (blockTime (wordLen w) n), hx_traj, shadows_limit_iff.mpr ⟨?_, ?_⟩⟩
    · refine (hlim1.comp (tendsto_blockTime_nat_toNat_atTop hw)).congr fun n ↦ ?_
      have hnonneg : (0 : ℤ) ≤ blockTime (wordLen w) n :=
        (Nat.cast_nonneg n).trans (natCast_le_blockTime hw n)
      dsimp only [Function.comp_def]; rw [Int.toNat_of_nonneg hnonneg, subdivideSeq_at_blockTime]
    · refine (hlim2.comp (tendsto_neg_blockTime_neg_atTop hw)).congr fun n ↦ ?_
      have hnonpos : blockTime (wordLen w) (-(n : ℤ)) ≤ 0 :=
        (blockTime_neg_le_neg_natCast hw n).trans (by omega)
      dsimp only [Function.comp_def]
      rw [Int.toNat_of_nonneg (by omega), neg_neg, subdivideSeq_at_blockTime]

/-- Positive `(α, A)`-direction of Theorem `t:generators`: when elements of `generatedSemigroup H`
have uniformly bounded word length `≤ M` in `H` (`M ≥ 1`), `(α, A)`-shadowing transfers from `H` to
`generatedSemigroup H`. -/
theorem HasShadowingProp.generatedSemigroup_of_shadow_average {H : Set (X → X)} {α : PseudoType}
    {M : ℕ} (hM1 : 1 ≤ M)
    (hM : ∀ g ∈ generatedSemigroup H, ∃ l : List (X → X),
      l ≠ [] ∧ l.length ≤ M ∧ (∀ h ∈ l, h ∈ H) ∧ l.foldr (· ∘ ·) id = g)
    (hcl : α = .single ∨ α = .singleBounded → ∀ x, IsClosed (stepSet (generatedSemigroup H) x))
    (hH : HasShadowingProp H α .average) :
    HasShadowingProp (generatedSemigroup H) α .average := by
  rcases H.eq_empty_or_nonempty with rfl | hHne
  · rwa [generatedSemigroup_empty]
  · rw [hasShadowingProp_iff] at hH ⊢
    intro δ hδ
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hM1
    have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    let δH : ℝ := δ / (2 * (M : ℝ))
    rcases hH δH (by positivity) with ⟨εH, hεH, hshadH⟩
    refine ⟨εH / 2, half_pos hεH, fun y hy ↦ ?_⟩
    rcases exists_subdivided_shadow hHne hcl hM hshadH hεH hy with
      ⟨w, hw, x', hwM, hx_traj, havg⟩
    let x : ℤ → X := fun n ↦ x' (blockTime (wordLen w) n)
    refine ⟨x, hx_traj, shadows_average_iff.mpr ?_⟩
    rw [hasCesaroLimsupLe_iff_forall_gt (fun _ ↦ dist_nonneg)]
    intro c' hc'; let η : ℝ := (c' - δ) / (2 * (M : ℝ)); have hη : 0 < η := by positivity
    have hlt_c' : δH < δH + η := by dsimp [δH]; linarith
    rcases mem_atTop_sets.mp ((shadows_average_iff.mp havg).eventually_le_of_gt hlt_c') with
      ⟨N₀, hN₀⟩
    refine mem_atTop_sets.mpr ⟨N₀, fun N hN ↦ ?_⟩
    let K : ℕ := M * N
    have hK_bound : twoSidedWindowAvg (fun k ↦ dist (x' k) (subdivideSeq w hw y k)) K ≤ δH + η :=
      hN₀ K (hN.trans (Nat.le_mul_of_pos_left N (Nat.lt_of_lt_of_le Nat.zero_lt_one hM1)))
    have himg_sub : (Finset.Icc (-(N : ℤ)) (N : ℤ)).image (blockTime (wordLen w)) ⊆
        Finset.Icc (-(K : ℤ)) (K : ℤ) := by
      intro k hk; rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
      simp only [Finset.mem_Icc] at hn ⊢
      have h1 : -((M : ℤ) * (N : ℤ)) ≤ blockTime (wordLen w) (-(N : ℤ)) :=
        neg_mul_le_blockTime_neg hwM N
      have h2 := (blockTime_strictMono hw).monotone hn.1
      have h3 := (blockTime_strictMono hw).monotone hn.2
      have h4 : blockTime (wordLen w) N ≤ (M : ℤ) * (N : ℤ) := blockTime_le_mul_of_le hwM N
      dsimp [K]; omega
    have hsum_le : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x n) (y n) ≤
        ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), dist (x' k) (subdivideSeq w hw y k) := by
      have heq : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x n) (y n) =
          ∑ k ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).image (blockTime (wordLen w)),
            dist (x' k) (subdivideSeq w hw y k) := by
        rw [Finset.sum_image (blockTime_strictMono hw).injective.injOn]
        exact Finset.sum_congr rfl fun n _ ↦ by dsimp [x]; rw [subdivideSeq_at_blockTime]
      rw [heq]; exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ ↦ dist_nonneg)
    have hNpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
    have hKpos : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
    have hratio : (2 * (K : ℝ) + 1) / (2 * (N : ℝ) + 1) ≤ (M : ℝ) := by
      rw [div_le_iff₀ hNpos]
      have hKreal : (K : ℝ) = (M : ℝ) * (N : ℝ) := by dsimp [K]; push_cast; ring
      nlinarith
    calc twoSidedWindowAvg (fun n ↦ dist (x n) (y n)) N
        = (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x n) (y n)) / (2 * (N : ℝ) + 1) :=
          twoSidedWindowAvg_def _ N
      _ ≤ (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), dist (x' k) (subdivideSeq w hw y k)) /
            (2 * (N : ℝ) + 1) := div_le_div_of_nonneg_right hsum_le hNpos.le
      _ = ((2 * (K : ℝ) + 1) / (2 * (N : ℝ) + 1)) *
            twoSidedWindowAvg (fun k ↦ dist (x' k) (subdivideSeq w hw y k)) K := by
          rw [twoSidedWindowAvg_def]; field_simp [hKpos.ne']
      _ ≤ (M : ℝ) * (δH + η) :=
          mul_le_mul hratio hK_bound (twoSidedWindowAvg_nonneg (fun _ ↦ dist_nonneg) K)
            (by positivity)
      _ ≤ c' := by dsimp [δH, η]; field_simp [hMpos.ne']; linarith

/-- If `H ⊆ H'`, `H' ⊆ generatedSemigroup H`, and `H'` is a map semigroup (so
`generatedSemigroup H = H'`), then `(generatedSemigroup H) ∈ 𝒮(α, β)` gives `H' ∈ 𝒮(α, β)`. -/
theorem HasShadowingProp.of_subset_of_isMapSemigroup {H H' : Set (X → X)} {α : PseudoType}
    {β : ShadowType} (hsub : H ⊆ H') (hgen : H' ⊆ generatedSemigroup H)
    (hsemi : IsMapSemigroup H') (hH : HasShadowingProp (generatedSemigroup H) α β) :
    HasShadowingProp H' α β := by
  have heq : generatedSemigroup H = H' :=
    Subset.antisymm ((generatedSemigroup_mono hsub).trans_eq
      (generatedSemigroup_eq_self_of_isMapSemigroup hsemi)) hgen
  rwa [heq] at hH

private lemma list_foldr_comp_append {Y : Type*} (l₁ l₂ : List (Y → Y)) :
    (l₁ ++ l₂).foldr (· ∘ ·) id = l₁.foldr (· ∘ ·) id ∘ l₂.foldr (· ∘ ·) id := by
  induction l₁ with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, List.foldr_cons, ih]; rfl

/-- Pigeonhole word-length bound: if `generatedSemigroup H` is finite, every element of
`generatedSemigroup H` is represented by a nonempty generator word in `H` of uniformly bounded
length `M ≥ 1` (`M = max 1 |generatedSemigroup H|`). -/
theorem exists_word_length_le_of_finite {Y : Type*} {H : Set (Y → Y)}
    (hfin : (generatedSemigroup H).Finite) :
    ∃ M ≥ 1, ∀ g ∈ generatedSemigroup H, ∃ l : List (Y → Y),
      l ≠ [] ∧ l.length ≤ M ∧ (∀ h ∈ l, h ∈ H) ∧ l.foldr (· ∘ ·) id = g := by
  classical
  refine ⟨max 1 hfin.toFinset.card, le_max_left _ _, fun g hg ↦ ?_⟩
  rcases mem_generatedSemigroup_iff.mp hg with ⟨l₀, hl₀, hH₀, hf₀⟩
  have hex : ∃ n : ℕ, ∃ l : List (Y → Y),
      l.length = n ∧ l ≠ [] ∧ (∀ h ∈ l, h ∈ H) ∧ l.foldr (· ∘ ·) id = g :=
    ⟨l₀.length, l₀, rfl, hl₀, hH₀, hf₀⟩
  set n := Nat.find hex
  rcases Nat.find_spec hex with ⟨l, hlen, hlne, hlH, hfold⟩
  have hcut : ∀ {a b : ℕ}, a < b → b < n →
      (l.drop a).foldr (· ∘ ·) id = (l.drop b).foldr (· ∘ ·) id → False := by
    intro a b hab hbn heq
    let l' := l.take a ++ l.drop b
    have hlen' : l'.length = a + (n - b) := by
      simp [l', List.length_take, List.length_drop, hlen]; omega
    have hfold' : l'.foldr (· ∘ ·) id = g := by
      dsimp only [l']
      rw [list_foldr_comp_append, ← heq, ← list_foldr_comp_append, List.take_append_drop, hfold]
    exact Nat.find_min hex (by omega : l'.length < n)
      ⟨l', rfl, List.ne_nil_of_length_pos (by omega), fun h hh ↦
        (List.mem_append.mp hh).elim (fun ht ↦ hlH h (List.mem_of_mem_take ht))
          (fun hd ↦ hlH h (List.mem_of_mem_drop hd)), hfold'⟩
  let sfx : Fin n → hfin.toFinset := fun i ↦
    ⟨(l.drop i.1).foldr (· ∘ ·) id, hfin.mem_toFinset.mpr (mem_generatedSemigroup_iff.mpr
      ⟨l.drop i.1, by rw [ne_eq, List.drop_eq_nil_iff, hlen]; exact not_le_of_gt i.2,
        fun h hh ↦ hlH h (List.mem_of_mem_drop hh), rfl⟩)⟩
  have hsfx_inj : Function.Injective sfx := fun i j hij ↦ by
    have heq : (l.drop i.1).foldr (· ∘ ·) id = (l.drop j.1).foldr (· ∘ ·) id :=
      Subtype.ext_iff.mp hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq_val | hgt
    · exact False.elim (hcut hlt j.2 heq)
    · exact Fin.ext heq_val
    · exact False.elim (hcut hgt i.2 heq.symm)
  have hcard : n ≤ hfin.toFinset.card := by
    simpa using Fintype.card_le_of_injective sfx hsfx_inj
  exact ⟨l, hlne, hlen.trans_le (hcard.trans (le_max_right _ _)), hlH, hfold⟩

/-- Sharp finite-semigroup transfer for Theorem `t:generators`: on any `MetricSpace`, if
`generatedSemigroup H` is finite, then **every** `(α, β)`-shadowing property transfers
unconditionally from `H` to `generatedSemigroup H` (both bounded word length and closed step-sets
hold automatically). -/
theorem HasShadowingProp.generatedSemigroup_of_finite {Y : Type*} [MetricSpace Y]
    {H : Set (Y → Y)} {α : PseudoType} {β : ShadowType}
    (hfin : (generatedSemigroup H).Finite) (hH : HasShadowingProp H α β) :
    HasShadowingProp (generatedSemigroup H) α β := by
  have hcl : α = .single ∨ α = .singleBounded → ∀ x, IsClosed (stepSet (generatedSemigroup H) x) :=
    fun _ x ↦ by rw [stepSet_def]; exact (hfin.image (fun g ↦ g x)).isClosed
  obtain ⟨M, hM1, hM⟩ := exists_word_length_le_of_finite hfin
  cases β with
  | uniform => exact hH.generatedSemigroup_of_shadow_uniform hcl
  | average => exact hH.generatedSemigroup_of_shadow_average hM1 hM hcl
  | limit => exact hH.generatedSemigroup_of_shadow_limit hcl

end GeneratorTransfer

/-! ### 4. Counterexample to unconditional equivalence across generating sets -/

section ZMod3Counterexample

@[instance_reducible]
private def zmod3MetricSpace : MetricSpace (ZMod 3) where
  dist x y := if x = y then 0 else 1
  dist_self x := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  dist_comm x y := by split_ifs with h1 h2 h2 <;> simp_all [eq_comm]
  dist_triangle x y z := by split_ifs <;> simp_all
  eq_of_dist_eq_zero {x y} h := by
    split_ifs at h with hxy
    · exact hxy
    · norm_num at h

attribute [local instance] zmod3MetricSpace

private def zmod3Step (x : ZMod 3) : ZMod 3 := x + 1
private def zmod3Pred (x : ZMod 3) : ZMod 3 := x - 1

private lemma zmod3_dist_eq (x y : ZMod 3) : dist x y = if x = y then 0 else 1 := rfl

private lemma generatedSemigroup_zmod3_eq :
    generatedSemigroup ({zmod3Step, zmod3Pred} : Set (ZMod 3 → ZMod 3)) =
      generatedSemigroup {zmod3Step} := by
  refine Subset.antisymm ?_ (generatedSemigroup_mono (singleton_subset_iff.mpr (mem_insert _ _)))
  rw [← generatedSemigroup_idem {zmod3Step}]
  refine generatedSemigroup_mono ?_
  rintro f (rfl | rfl)
  · exact subset_generatedSemigroup _ (mem_singleton _)
  · have hcomp : zmod3Step ∘ zmod3Step = zmod3Pred := by ext x; fin_cases x <;> rfl
    rw [← hcomp]
    exact comp_mem_generatedSemigroup (subset_generatedSemigroup _ (mem_singleton _))
      (subset_generatedSemigroup _ (mem_singleton _))

private lemma zmod3_mem_stepSet_pair_iff (x y : ZMod 3) :
    y ∈ stepSet ({zmod3Step, zmod3Pred} : Set (ZMod 3 → ZMod 3)) x ↔ y = x + 1 ∨ y = x - 1 := by
  simp [mem_stepSet_iff, zmod3Step, zmod3Pred, eq_comm]

private lemma zmod3_stepGap_pair_eq (x y : ZMod 3) :
    stepGap ({zmod3Step, zmod3Pred} : Set (ZMod 3 → ZMod 3)) x y =
      if y = x + 1 ∨ y = x - 1 then 0 else 1 := by
  split_ifs with h
  · exact stepGap_eq_zero_of_mem_stepSet ((zmod3_mem_stepSet_pair_iff x y).mpr h)
  · refine le_antisymm ((stepGap_le_dist (mem_insert zmod3Step _) x y).trans ?_) ?_
    · rw [zmod3_dist_eq]; split_ifs <;> norm_num
    · rw [le_stepGap_iff (insert_nonempty _ _)]
      rintro g (rfl | rfl) <;> rw [zmod3_dist_eq] <;> split_ifs with heq
      · exact absurd (Or.inl (by simpa [zmod3Step, eq_comm] using heq)) h
      · exact le_rfl
      · exact absurd (Or.inr (by simpa [zmod3Pred, eq_comm] using heq)) h
      · exact le_rfl

private def zmod3Bridge (u v : ZMod 3) : ZMod 3 :=
  if v = u then u + 1 else if v = u + 1 then u - 1 else u + 1

private lemma zmod3Bridge_left (u v : ZMod 3) :
    zmod3Bridge u v ∈ stepSet ({zmod3Step, zmod3Pred} : Set (ZMod 3 → ZMod 3)) u := by
  rw [zmod3_mem_stepSet_pair_iff]; revert u v; decide

private lemma zmod3Bridge_right (u v : ZMod 3) :
    v ∈ stepSet ({zmod3Step, zmod3Pred} : Set (ZMod 3 → ZMod 3)) (zmod3Bridge u v) := by
  rw [zmod3_mem_stepSet_pair_iff]; revert u v; decide

private lemma hasShadowingProp_zmod3_pair_single_limit :
    HasShadowingProp ({zmod3Step, zmod3Pred} : Set (ZMod 3 → ZMod 3)) .single .limit := by
  let φ : ℤ → ℝ := fun k ↦ if k = -1 then 1 else 0
  have hφ : Tendsto φ (cocompact ℤ) (nhds 0) := by
    rw [tendsto_cocompact_int_iff]
    refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ mem_atTop_sets.mpr ⟨0, fun n _ ↦ ?_⟩,
      Metric.tendsto_nhds.mpr fun ε hε ↦ mem_atTop_sets.mpr ⟨2, fun n hn ↦ ?_⟩⟩
    · change dist (if (n : ℤ) = -1 then (1 : ℝ) else 0) 0 < ε
      rw [ite_eq_right_iff.mpr (fun h : (n : ℤ) = -1 ↦ by omega), dist_self]; exact hε
    · change dist (if -(n : ℤ) = -1 then (1 : ℝ) else 0) 0 < ε
      rw [ite_eq_right_iff.mpr (fun h : -(n : ℤ) = -1 ↦ by omega), dist_self]; exact hε
  refine HasStrongSinglePerturbation.hasShadowingProp_single_limit ?_ hφ
  rw [hasStrongSinglePerturbation_iff]
  refine ⟨fun k ↦ by dsimp [φ]; split_ifs <;> norm_num, fun t₀ y hy ↦ ?_⟩
  let x : ℤ → ZMod 3 := fun k ↦ if k = t₀ - 1 then zmod3Bridge (y (t₀ - 2)) (y t₀) else y k
  refine ⟨x, isTrajectory_iff.mpr fun k ↦ ?_, approximatesStrongly_iff.mpr fun k ↦ ?_⟩
  · by_cases hk1 : k = t₀ - 1
    · subst hk1
      have hxk : x (t₀ - 1) = zmod3Bridge (y (t₀ - 2)) (y t₀) :=
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      have hxk1 : x (t₀ - 1 + 1) = y t₀ := by
        dsimp [x]; rw [ite_eq_right_iff.mpr (fun h : t₀ - 1 + 1 = t₀ - 1 ↦ by omega),
          show t₀ - 1 + 1 = t₀ by omega]
      rw [hxk, hxk1]; exact zmod3Bridge_right (y (t₀ - 2)) (y t₀)
    · have hxk : x k = y k := ite_eq_right_iff.mpr fun h ↦ absurd h hk1
      rw [hxk]
      by_cases hk2 : k + 1 = t₀ - 1
      · have hk' : k = t₀ - 2 := by omega
        subst hk'
        have hxk1 : x (t₀ - 2 + 1) = zmod3Bridge (y (t₀ - 2)) (y t₀) :=
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
        rw [hxk1]; exact zmod3Bridge_left (y (t₀ - 2)) (y t₀)
      · have hxk1 : x (k + 1) = y (k + 1) := ite_eq_right_iff.mpr fun h ↦ absurd h hk2
        rw [hxk1]
        exact mem_stepSet_of_stepGap_eq_zero_of_finite (insert_nonempty _ _) (Set.toFinite _)
          (notMem_perturbationSet_iff.mp (by simp [hy, hk1]))
  · by_cases hk1 : k = t₀ - 1
    · subst hk1
      have ht0 := mem_perturbationSet_iff.mp (by simp [hy] :
        t₀ - 1 ∈ perturbationSet ({zmod3Step, zmod3Pred} : Set (ZMod 3 → ZMod 3)) y)
      rw [show t₀ - 1 + 1 = t₀ by omega] at ht0
      rw [zmod3_stepGap_pair_eq] at ht0; split_ifs at ht0 with hstep
      · linarith
      · have hgap1 : stepGap ({zmod3Step, zmod3Pred} : Set (ZMod 3 → ZMod 3))
            (y (t₀ - 1)) (y t₀) = 1 := by
          rw [zmod3_stepGap_pair_eq]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hstep
        have hphi1 : φ (t₀ - 1 - t₀) = 1 := ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
        rw [hgap1, hphi1, mul_one, zmod3_dist_eq]; split_ifs <;> norm_num
    · have hxk : x k = y k := ite_eq_right_iff.mpr fun h ↦ absurd h hk1
      rw [hxk, zmod3_dist_eq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact mul_nonneg (by dsimp [φ]; split_ifs <;> norm_num) (stepGap_nonneg _ _ _)

private lemma hasShadowingProp_zmod3_pair_average :
    HasShadowingProp ({zmod3Step, zmod3Pred} : Set (ZMod 3 → ZMod 3)) .average .average := by
  classical
  rw [hasShadowingProp_iff]; intro δ hδ
  refine ⟨δ / 2, half_pos hδ, fun y hy ↦ ?_⟩
  let G := ({zmod3Step, zmod3Pred} : Set (ZMod 3 → ZMod 3))
  let x : ℤ → ZMod 3 := fun k ↦
    if k % 2 = 0 then y k
    else if y k ∈ stepSet G (y (k - 1)) ∧ y (k + 1) ∈ stepSet G (y k) then y k
    else zmod3Bridge (y (k - 1)) (y (k + 1))
  refine ⟨x, isTrajectory_iff.mpr fun k ↦ ?_, shadows_average_iff.mpr ?_⟩
  · by_cases hk : k % 2 = 0
    · have hxk : x k = y k := ite_eq_left_iff.mpr fun h ↦ absurd hk h
      rw [hxk]; dsimp [x]; rw [ite_eq_right_iff.mpr (fun h : (k + 1) % 2 = 0 ↦ by omega)]
      split_ifs with hok
      · simpa [G, zmod3_mem_stepSet_pair_iff] using hok.1
      · rw [show k + 1 - 1 = k by ring, show k + 1 + 1 = k + 2 by ring]
        exact zmod3Bridge_left (y k) (y (k + 2))
    · have hxk1 : x (k + 1) = y (k + 1) :=
        ite_eq_left_iff.mpr fun h ↦ absurd (show (k + 1) % 2 = 0 by omega) h
      rw [hxk1]; dsimp [x]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      split_ifs with hok
      · exact hok.2
      · exact zmod3Bridge_right (y (k - 1)) (y (k + 1))
  · rcases isPseudoTrajectory_average_iff.mp hy with ⟨_, hces⟩
    have hle_sum : ∀ k : ℤ, dist (x k) (y k) ≤
        stepGap G (y (k - 1)) (y k) + stepGap G (y k) (y (k + 1)) := by
      intro k; dsimp [x]; split_ifs with hk hok
      · rw [zmod3_dist_eq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact add_nonneg (stepGap_nonneg _ _ _) (stepGap_nonneg _ _ _)
      · rw [zmod3_dist_eq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact add_nonneg (stepGap_nonneg _ _ _) (stepGap_nonneg _ _ _)
      · have hdist1 : dist (zmod3Bridge (y (k - 1)) (y (k + 1))) (y k) ≤ 1 := by
          rw [zmod3_dist_eq]; split_ifs <;> norm_num
        rw [not_and_or] at hok
        rcases hok with hnot1 | hnot2
        · have hg1 : stepGap G (y (k - 1)) (y k) = 1 := by
            rw [zmod3_stepGap_pair_eq]
            exact ite_eq_right_iff.mpr fun h ↦ absurd ((zmod3_mem_stepSet_pair_iff _ _).mpr h) hnot1
          linarith [stepGap_nonneg G (y k) (y (k + 1))]
        · have hg2 : stepGap G (y k) (y (k + 1)) = 1 := by
            rw [zmod3_stepGap_pair_eq]
            exact ite_eq_right_iff.mpr fun h ↦ absurd ((zmod3_mem_stepSet_pair_iff _ _).mpr h) hnot2
          linarith [stepGap_nonneg G (y (k - 1)) (y k)]
    have hbdd : ∃ B, ∀ k, |stepGap G (y k) (y (k + 1))| ≤ B := ⟨1, fun k ↦ by
      rw [abs_of_nonneg (stepGap_nonneg _ _ _), zmod3_stepGap_pair_eq]; split_ifs <;> norm_num⟩
    have hshift : HasCesaroLimsupLe (fun k ↦ stepGap G (y (k - 1)) (y k)) (δ / 2) := by
      have hs := hasCesaroLimsupLe_shift hbdd (-1) hces
      have hfn : (fun k : ℤ ↦ stepGap G (y (k + -1)) (y (k + -1 + 1))) =
          fun k : ℤ ↦ stepGap G (y (k - 1)) (y k) := funext fun k ↦ by
        rw [show k + -1 = k - 1 by ring, show k - 1 + 1 = k by ring]
      rwa [hfn] at hs
    exact ((hshift.add (fun _ ↦ stepGap_nonneg _ _ _) (fun _ ↦ stepGap_nonneg _ _ _) hces).mono_left
      (fun _ ↦ dist_nonneg) hle_sum).mono_right (by linarith)

private lemma zmod3_step_trajectory_formula {x : ℤ → ZMod 3} (hx : IsTrajectory {zmod3Step} x)
    (k : ℤ) : x k = x 0 + (k : ZMod 3) := by
  have hstep : ∀ i : ℤ, x (i + 1) = x i + 1 := fun i ↦ by
    rcases mem_stepSet_iff.mp (isTrajectory_iff.mp hx i) with ⟨g, hg, hgx⟩
    rw [mem_singleton_iff] at hg; subst hg; simpa [zmod3Step] using hgx.symm
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => rw [hstep, ih]; push_cast; ring
  | pred n ih =>
    have h1 := hstep (-(n : ℤ) - 1)
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring, ih] at h1
    calc x (-(n : ℤ) - 1) = x (-(n : ℤ) - 1) + 1 - 1 := by ring
      _ = x 0 + ((-(n : ℤ) : ℤ) : ZMod 3) - 1 := by rw [← h1]
      _ = x 0 + ((-(n : ℤ) - 1 : ℤ) : ZMod 3) := by push_cast; ring

private def zmod3JumpSeq (k : ℤ) : ZMod 3 :=
  if k ≤ 0 then (k : ZMod 3) else (k : ZMod 3) + 1

private lemma zmod3JumpSeq_perturbationSet : perturbationSet {zmod3Step} zmod3JumpSeq = {0} := by
  ext k
  simp only [mem_perturbationSet_iff, stepGap_singleton, zmod3Step, zmod3_dist_eq,
    mem_singleton_iff]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [zmod3JumpSeq, hk.le, show k + 1 ≤ 0 by omega, hk.ne]
  · simp [zmod3JumpSeq]
  · simp [zmod3JumpSeq, show ¬ k ≤ 0 by omega, show ¬ k + 1 ≤ 0 by omega, add_assoc, hk.ne']

private lemma zmod3_step_traj_ne_jump {x : ℤ → ZMod 3} (hx : IsTrajectory {zmod3Step} x) :
    (x 0 = 0 → ∀ k : ℤ, 1 ≤ k → dist (x k) (zmod3JumpSeq k) = 1) ∧
    (x 0 ≠ 0 → ∀ k : ℤ, k ≤ 0 → dist (x k) (zmod3JumpSeq k) = 1) := by
  refine ⟨fun hx0 k hk ↦ ?_, fun hx0 k hk ↦ ?_⟩
  · have hne : x k ≠ zmod3JumpSeq k := by
      rw [zmod3_step_trajectory_formula hx, hx0, zero_add]; dsimp [zmod3JumpSeq]
      rw [ite_eq_right_iff.mpr (fun h : k ≤ 0 ↦ by omega)]
      intro heq; have h01 : (0 : ZMod 3) = 1 := by simpa using congrArg (· - (k : ZMod 3)) heq
      revert h01; decide
    rw [zmod3_dist_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  · have hne : x k ≠ zmod3JumpSeq k := by
      rw [zmod3_step_trajectory_formula hx]; dsimp [zmod3JumpSeq]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
      intro heq; apply hx0; simpa using congrArg (· - (k : ZMod 3)) heq
    rw [zmod3_dist_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

private lemma not_hasShadowingProp_zmod3_step_single_limit :
    ¬ HasShadowingProp ({zmod3Step} : Set (ZMod 3 → ZMod 3)) .single .limit := by
  rw [hasShadowingProp_iff]; push Not
  refine ⟨1, zero_lt_one, fun ε _ ↦ ⟨zmod3JumpSeq,
    isPseudoTrajectory_single_iff.mpr ⟨0, zmod3JumpSeq_perturbationSet⟩, fun x hx hshad ↦ ?_⟩⟩
  rcases shadows_limit_iff.mp hshad with ⟨htend1, htend2⟩
  rcases zmod3_step_traj_ne_jump hx with ⟨hpos, hneg⟩
  by_cases hx0 : x 0 = 0
  · rcases mem_atTop_sets.mp (Metric.tendsto_nhds.mp htend1 (1 / 2) (by norm_num)) with ⟨N, hN⟩
    have h1 : dist (dist (x ((N + 1 : ℕ) : ℤ)) (zmod3JumpSeq ((N + 1 : ℕ) : ℤ))) 0 < 1 / 2 :=
      hN (N + 1) (Nat.le_succ N)
    rw [Real.dist_eq, sub_zero, hpos hx0 _ (by omega), abs_one] at h1; norm_num at h1
  · rcases mem_atTop_sets.mp (Metric.tendsto_nhds.mp htend2 (1 / 2) (by norm_num)) with ⟨N, hN⟩
    have h1 : dist (dist (x (-(N : ℤ))) (zmod3JumpSeq (-(N : ℤ)))) 0 < 1 / 2 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, hneg hx0 _ (by omega), abs_one] at h1; norm_num at h1

private lemma not_hasShadowingProp_zmod3_step_average :
    ¬ HasShadowingProp ({zmod3Step} : Set (ZMod 3 → ZMod 3)) .average .average := by
  rw [hasShadowingProp_iff]; push Not
  refine ⟨1 / 4, by norm_num, fun ε hε ↦ ⟨zmod3JumpSeq,
    IsPseudoTrajectory.average_of_single hε.le
      (isPseudoTrajectory_single_iff.mpr ⟨0, zmod3JumpSeq_perturbationSet⟩), fun x hx hshad ↦ ?_⟩⟩
  rcases mem_atTop_sets.mp ((shadows_average_iff.mp hshad).eventually_le_of_gt
    (by norm_num : (1 / 4 : ℝ) < 1 / 3)) with ⟨N₀, hN₀⟩
  set N := max N₀ 2
  have havg : twoSidedWindowAvg (fun k ↦ dist (x k) (zmod3JumpSeq k)) N ≤ 1 / 3 :=
    hN₀ N (le_max_left N₀ 2)
  rcases zmod3_step_traj_ne_jump hx with ⟨hpos_ne, hneg_ne⟩
  have hsum_ge : (N : ℝ) ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (zmod3JumpSeq k) := by
    by_cases hx0 : x 0 = 0
    · let S : Finset ℤ := Finset.Icc 1 (N : ℤ)
      have hcard : ((S.card : ℕ) : ℝ) = (N : ℝ) := by
        have hc : S.card = N := by dsimp [S]; rw [Int.card_Icc]; omega
        exact_mod_cast hc
      calc (N : ℝ) = ∑ _ ∈ S, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
        _ ≤ ∑ k ∈ S, dist (x k) (zmod3JumpSeq k) := Finset.sum_le_sum fun k hk ↦ by
            simp only [S, Finset.mem_Icc] at hk; rw [hpos_ne hx0 k hk.1]
        _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (zmod3JumpSeq k) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ by simp only [S, Finset.mem_Icc] at hk ⊢; omega) (fun _ _ _ ↦ dist_nonneg)
    · let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (-1)
      have hcard : ((S.card : ℕ) : ℝ) = (N : ℝ) := by
        have hc : S.card = N := by dsimp [S]; rw [Int.card_Icc]; omega
        exact_mod_cast hc
      calc (N : ℝ) = ∑ _ ∈ S, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
        _ ≤ ∑ k ∈ S, dist (x k) (zmod3JumpSeq k) := Finset.sum_le_sum fun k hk ↦ by
            simp only [S, Finset.mem_Icc] at hk; rw [hneg_ne hx0 k (by omega)]
        _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (zmod3JumpSeq k) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ by simp only [S, Finset.mem_Icc] at hk ⊢; omega) (fun _ _ _ ↦ dist_nonneg)
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N₀ 2
  have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  rw [twoSidedWindowAvg_def, div_le_iff₀ hpos] at havg
  have hbound : (N : ℝ) ≤ 1 / 3 * (2 * (N : ℝ) + 1) := hsum_ge.trans havg
  have h3 : 3 * (N : ℝ) ≤ 2 * (N : ℝ) + 1 := by linarith
  linarith

/-- Counterexample showing that two generating sets of the same semigroup on a compact (hence
complete) metric space need not share `(A, A)`- or `(S, L)`-shadowing. -/
theorem exists_same_semigroup_generators_not_equiv_shadowing :
    ∃ (X : Type) (_ : MetricSpace X) (G₁ G₂ : Set (X → X)),
      CompactSpace X ∧
      generatedSemigroup G₁ = generatedSemigroup G₂ ∧
      HasShadowingProp G₁ .average .average ∧ ¬ HasShadowingProp G₂ .average .average ∧
      HasShadowingProp G₁ .single .limit ∧ ¬ HasShadowingProp G₂ .single .limit :=
  ⟨ZMod 3, zmod3MetricSpace, {zmod3Step, zmod3Pred}, {zmod3Step},
    Finite.compactSpace, generatedSemigroup_zmod3_eq,
    hasShadowingProp_zmod3_pair_average, not_hasShadowingProp_zmod3_step_average,
    hasShadowingProp_zmod3_pair_single_limit, not_hasShadowingProp_zmod3_step_single_limit⟩

end ZMod3Counterexample

end Papers.arxiv_2501_00834
