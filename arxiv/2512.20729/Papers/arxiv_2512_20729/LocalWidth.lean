module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darren J. Edwards, "Shifted Partial
   Derivative Polynomial Rank and Codimension", arXiv:2512.20729,
   https://arxiv.org/abs/2512.20729. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Sym.Card
public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import Papers.arxiv_2512_20729.Foundational

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.OfFn

/-!
# Local-Width Computation Model, Block Invariance, and Profile Counting

This module formalizes Sections 7.1–7.6 of Darren J. Edwards, *Shifted Partial Derivative
Polynomial Rank and Codimension* (`arXiv:2512.20729`):

* Local-width computation model (`subsec:model-defs`, `def:interface-anonymous-profile`):
  interfaces, blocks, live sets, width `R`, bounded-length local update words `WordLe Alph q`, and
  interface-anonymous profile histograms `ProfileHistogram Alph q R` /
  `ExactProfileHistogram Alph q R`.
* `block_perm_invariance` (`lem:block-perm-invariance`): within-block permutations push through
  the Khatri–Rao block assembly (`PaperLib.LinearAlgebra.Matrix.CrossApproximation`) as invertible
  row/column permutation matrices and preserve window-level SPDP rank.
* `constant_local_change_budget` & `finite_monoid_word_bound` (`lem:constant-local-change-budget`):
  finiteness of the local transformation monoid and bounded normal-form length `q = O(1)` yield a
  constant bound on local type changes per live interface, independent of `n, κ, ℓ`.
* `profile_compression_removes_kappa`, `poly_many_profiles`, and `constant_type_profile_bound`
  (`lem:profile-compression-removes-kappa`, `cor:poly-many-profiles`,
  `lem:constant-type-profile-bound`): stars-and-bars profile counts
  `choose(R + S' - 1, S' - 1) ≤ choose(qR + S', S') = R^{O(1)}` independent of `κ`.
* `monomial_coordinate_budget` (`lem:monomial-coordinate-budget`): exact bound
  `(ℓ + 1) B^κ n^{κ + ℓ}` and `n^{O(log n)}` bound in the logarithmic regime.
* `counting_kappa_step_profiles` (`lem:counting-kappa-step-profiles`): ordered `κ`-step transition
  count `(log n)^{O(κ)}` and its `exp(O(log n · log log n))` conversion.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2512_20729

open MvPolynomial

/-! ### Section 7.1: Local-width model definitions and profile histograms -/

/-- A local-width computation over finite interface set `ι` partitioned into `m` blocks across
`T` computation steps (`subsec:model-defs`, `main.tex:822-832`). -/
@[ext] structure LocalWidthComputation (ι : Type*) (m T : ℕ) where
  /-- Assignment of each interface to its block. -/
  block : ι → Fin m
  /-- Subset of live interfaces at step `t`. -/
  live : Fin T → Finset ι

/-- The live-interface width `R := max_t |L_t|` of a local-width computation (`main.tex:830`). -/
def LocalWidthComputation.width {ι : Type*} {m T : ℕ}
    (M : LocalWidthComputation ι m T) : ℕ :=
  Finset.univ.sup fun t ↦ (M.live t).card

/-- Every step has at most `M.width` live interfaces. -/
theorem LocalWidthComputation.card_live_le_width {ι : Type*} {m T : ℕ}
    (M : LocalWidthComputation ι m T) (t : Fin T) : (M.live t).card ≤ M.width :=
  Finset.le_sup (f := fun s ↦ (M.live s).card) (Finset.mem_univ t)

/-- Local update words of length at most `q` over alphabet `Alph`: `Alph^{≤ q} = ⋃_{j=0}^q Alph^j`
(`main.tex:854`, `906`). -/
abbrev WordLe (Alph : Type*) (q : ℕ) : Type _ :=
  { w : List Alph // w.length ≤ q }

private lemma sigma_fin_eq {Alph : Type*} {q n m : ℕ} {hn : n < q + 1} {hm : m < q + 1}
    {f : Fin n → Alph} {g : Fin m → Alph} (hnm : n = m)
    (hfg : ∀ i : Fin n, f i = g (i.cast hnm)) :
    (⟨⟨n, hn⟩, f⟩ : Σ j : Fin (q + 1), Fin j.1 → Alph) = ⟨⟨m, hm⟩, g⟩ := by
  subst hnm
  congr 1
  funext i
  exact hfg i

/-- Equivalence between `WordLe Alph q` and `Σ j : Fin (q + 1), Fin j.1 → Alph`. -/
def wordLeEquiv (Alph : Type*) (q : ℕ) :
    WordLe Alph q ≃ Σ j : Fin (q + 1), Fin j.1 → Alph where
  toFun w := ⟨⟨w.1.length, Nat.lt_succ_of_le w.2⟩, fun i ↦ w.1.get i⟩
  invFun p := ⟨List.ofFn p.2, by simp [Nat.le_of_lt_succ p.1.2]⟩
  left_inv w := by
    apply Subtype.ext
    simp
  right_inv p := by
    rcases p with ⟨⟨j, hj⟩, f⟩
    exact sigma_fin_eq List.length_ofFn fun i ↦ by simp; rfl

instance {Alph : Type*} [Fintype Alph] (q : ℕ) : Fintype (WordLe Alph q) :=
  Fintype.ofEquiv _ (wordLeEquiv Alph q).symm

/-- Exact cardinality `|Alph^{≤ q}| = ∑_{t=0}^q |Alph|^t` (`main.tex:1229`). -/
theorem card_wordLe (Alph : Type*) [Fintype Alph] (q : ℕ) :
    Fintype.card (WordLe Alph q) = ∑ t ∈ Finset.range (q + 1), (Fintype.card Alph) ^ t := by
  rw [Fintype.card_congr (wordLeEquiv Alph q), Fintype.card_sigma, Fin.sum_univ_eq_sum_range
    (fun t ↦ Fintype.card (Fin t → Alph))]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Fintype.card_fun, Fintype.card_fin]

/-- `Alph^{≤ q}` is always nonempty (contains the empty word `[]`), so `1 ≤ |Alph^{≤ q}|`. -/
theorem one_le_card_wordLe (Alph : Type*) [Fintype Alph] (q : ℕ) :
    1 ≤ Fintype.card (WordLe Alph q) := by
  have : Nonempty (WordLe Alph q) := ⟨⟨[], Nat.zero_le q⟩⟩
  exact Fintype.card_pos

/-- Interface-anonymous profile histogram `h : Alph^{≤ q} → ℕ` with total mass at most `R`
(`def:interface-anonymous-profile`, `main.tex:911-922`). -/
@[ext] structure ProfileHistogram (Alph : Type*) [Fintype Alph] (q R : ℕ) where
  /-- Count of live interfaces realizing each local normal form `σ ∈ Alph^{≤ q}`. -/
  count : WordLe Alph q → ℕ
  /-- Total live-interface mass bound `∑_σ h(σ) ≤ R`. -/
  total_le : ∑ σ : WordLe Alph q, count σ ≤ R

/-- Interface-anonymous profile histogram `h : Alph^{≤ q} → ℕ` with exact live-interface count
`∑_σ h(σ) = R` (`lem:profile-compression-removes-kappa`, `main.tex:1168`). -/
@[ext] structure ExactProfileHistogram (Alph : Type*) [Fintype Alph] (q R : ℕ) where
  /-- Count of live interfaces realizing each local normal form `σ ∈ Alph^{≤ q}`. -/
  count : WordLe Alph q → ℕ
  /-- Exact live-interface mass `∑_σ h(σ) = R`. -/
  total_eq : ∑ σ : WordLe Alph q, count σ = R

instance {Alph : Type*} [Fintype Alph] {q R : ℕ} :
    DecidableEq (ProfileHistogram Alph q R) :=
  fun a b ↦ decidable_of_iff (a.count = b.count)
    ⟨fun h ↦ ProfileHistogram.ext h, fun h ↦ h ▸ rfl⟩

instance {Alph : Type*} [Fintype Alph] {q R : ℕ} :
    DecidableEq (ExactProfileHistogram Alph q R) :=
  fun a b ↦ decidable_of_iff (a.count = b.count)
    ⟨fun h ↦ ExactProfileHistogram.ext h, fun h ↦ h ▸ rfl⟩

/-- Profile histogram induced by a canonical window with live set `live` (`|live| ≤ R`) and
interface normal-form assignment `nf : ι → WordLe Alph q`. -/
def windowProfile {ι Alph : Type*} [Fintype Alph] [DecidableEq Alph] {q R : ℕ}
    (live : Finset ι) (nf : ι → WordLe Alph q) (hR : live.card ≤ R) :
    ProfileHistogram Alph q R where
  count σ := (live.filter fun i ↦ nf i = σ).card
  total_le := by
    have hsum : (∑ σ : WordLe Alph q, (live.filter fun i ↦ nf i = σ).card) = live.card := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := nf) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    exact hsum.le.trans hR

/-- Exact-mass profile histogram induced by a window with `|live| = R`. -/
def windowExactProfile {ι Alph : Type*} [Fintype Alph] [DecidableEq Alph] {q R : ℕ}
    (live : Finset ι) (nf : ι → WordLe Alph q) (hR : live.card = R) :
    ExactProfileHistogram Alph q R where
  count σ := (live.filter fun i ↦ nf i = σ).card
  total_eq := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := nf) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), hR]

/-! ### Lemma `lem:block-perm-invariance` (`main.tex:924-1039`) -/

/-- Right-permutation identity for the binary Khatri–Rao product (`eq:kr-right`,
`main.tex:1001`). -/
theorem khatriRao_submatrix_right {m n k R : Type*} [Mul R]
    (A : Matrix m k R) (B : Matrix n k R) (π : Equiv.Perm k) :
    (A.submatrix id π).khatriRao (B.submatrix id π) = (A.khatriRao B).submatrix id π := by
  ext ⟨i, j⟩ c
  rfl

/-- Iterated Khatri–Rao equivariance under per-block row permutations `ρ` and a shared column
permutation `π` (`main.tex:1006-1017`). -/
theorem piKhatriRao_submatrix_perm {ι : Type*} [Fintype ι] {α : ι → Type*} {k R : Type*}
    [CommMonoid R] (T : (j : ι) → Matrix (α j) k R)
    (ρ : (j : ι) → Equiv.Perm (α j)) (π : Equiv.Perm k) :
    Matrix.piKhatriRao (fun j ↦ (T j).submatrix (ρ j) π) =
      (Matrix.piKhatriRao T).submatrix (fun idx j ↦ ρ j (idx j)) π := by
  ext idx c
  simp [Matrix.piKhatriRao_apply]

/-- A permutation matrix `P_e` over a ring `R` indexed by a finite type `α` is invertible. -/
private lemma isUnit_permMatrix {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (e : Equiv.Perm α) : IsUnit ((1 : Matrix α α R).submatrix e id) := by
  refine ⟨⟨(1 : Matrix α α R).submatrix e id, (1 : Matrix α α R).submatrix e.symm id, ?_, ?_⟩, rfl⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
    rw [Finset.sum_eq_single (e i)]
    · simp
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  · ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
    rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi; exact (hi (Finset.mem_univ _)).elim

/-- **Lemma (`lem:block-perm-invariance`, `main.tex:924-940`)**: Within-block permutations of
interface coordinates push through the Khatri–Rao block assembly and invariant row/column
selections as invertible left/right permutation matrices `L, R`, preserving SPDP rank. -/
theorem block_perm_invariance {m : ℕ} {α : Fin m → Type*} {k F : Type*}
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] [Fintype k] [DecidableEq k] [Field F]
    (T T' : (j : Fin m) → Matrix (α j) k F)
    (ρ : (j : Fin m) → Equiv.Perm (α j)) (π : Equiv.Perm k)
    (hT : ∀ j, T' j = (T j).submatrix (ρ j) π)
    (rowSel : ((j : Fin m) → α j) → Prop) [DecidablePred rowSel]
    (colSel : k → Prop) [DecidablePred colSel]
    (hrow : ∀ idx, rowSel (fun j ↦ ρ j (idx j)) ↔ rowSel idx)
    (hcol : ∀ c, colSel (π c) ↔ colSel c) :
    let M : Matrix { idx // rowSel idx } { c // colSel c } F :=
      (Matrix.piKhatriRao T).submatrix Subtype.val Subtype.val
    let M' : Matrix { idx // rowSel idx } { c // colSel c } F :=
      (Matrix.piKhatriRao T').submatrix Subtype.val Subtype.val
    (∃ (L : Matrix { idx // rowSel idx } { idx // rowSel idx } F)
       (R : Matrix { c // colSel c } { c // colSel c } F),
       IsUnit L ∧ IsUnit R ∧ M' = L * M * R) ∧
    M'.rank = M.rank := by
  intro M M'
  let eRow : Equiv.Perm { idx // rowSel idx } :=
    { toFun := fun x ↦ ⟨fun j ↦ ρ j (x.1 j), (hrow x.1).2 x.2⟩
      invFun := fun x ↦ ⟨fun j ↦ (ρ j).symm (x.1 j), by
        have h := (hrow (fun j ↦ (ρ j).symm (x.1 j))).1
        have heq : (fun j ↦ ρ j ((ρ j).symm (x.1 j))) = x.1 :=
          funext fun j ↦ (ρ j).apply_symm_apply _
        exact h (heq.symm ▸ x.2)⟩
      left_inv := fun x ↦ by ext j; simp
      right_inv := fun x ↦ by ext j; simp }
  let eCol : Equiv.Perm { c // colSel c } :=
    { toFun := fun c ↦ ⟨π c.1, (hcol c.1).2 c.2⟩
      invFun := fun c ↦ ⟨π.symm c.1, by
        have h := (hcol (π.symm c.1)).1
        exact h ((π.apply_symm_apply c.1).symm ▸ c.2)⟩
      left_inv := fun c ↦ by ext; simp
      right_inv := fun c ↦ by ext; simp }
  have hsub : M' = M.submatrix eRow eCol := by
    ext x c
    have hTfun : T' = fun j ↦ (T j).submatrix (ρ j) π := funext hT
    simp only [M, M', hTfun, piKhatriRao_submatrix_perm, Matrix.submatrix_apply, eRow, eCol,
      Equiv.coe_fn_mk]
  let L : Matrix { idx // rowSel idx } { idx // rowSel idx } F :=
    (1 : Matrix _ _ F).submatrix eRow id
  let R : Matrix { c // colSel c } { c // colSel c } F :=
    (1 : Matrix _ _ F).submatrix id eCol
  have hL : IsUnit L := isUnit_permMatrix eRow
  have hR : IsUnit R := by
    have hEq : R = (1 : Matrix _ _ F).submatrix eCol.symm id := by
      ext a b
      simp only [R, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
      exact if_congr (Equiv.symm_apply_eq eCol).symm rfl rfl
    rw [hEq]
    exact isUnit_permMatrix eCol.symm
  have hmul : M' = L * M * R := by
    rw [hsub]
    ext x c
    simp only [L, R, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  refine ⟨⟨L, R, hL, hR, hmul⟩, ?_⟩
  rw [hsub, Matrix.rank_submatrix]

/-! ### Lemma `lem:constant-local-change-budget` (`main.tex:1041-1119`) -/

/-- Number of local type changes experienced by interface `i` when a sequence of local update
functions is applied starting from configuration `init` (`main.tex:1110`). -/
def localTypeChanges {N Alph : Type*} [DecidableEq Alph] (i : N) :
    (N → Alph) → List ((N → Alph) → (N → Alph)) → ℕ
  | _, [] => 0
  | cfg, u :: rest =>
    (if u cfg i ≠ cfg i then 1 else 0) + localTypeChanges i (u cfg) rest

/-- Every step can change the local type at interface `i` at most once. -/
theorem localTypeChanges_le_length {N Alph : Type*} [DecidableEq Alph] (i : N)
    (cfg : N → Alph) (steps : List ((N → Alph) → (N → Alph))) :
    localTypeChanges i cfg steps ≤ steps.length := by
  induction steps generalizing cfg with
  | nil => simp [localTypeChanges]
  | cons u rest ih =>
    simp only [localTypeChanges, List.length_cons]
    have h1 := ih (u cfg)
    split_ifs <;> omega

/-- Compose a word of local transformations `u₁, ..., u_T` from left to right (`u_T ∘ ... ∘ u₁`). -/
def composeUpdates {α : Type*} : List (α → α) → (α → α)
  | [] => id
  | u :: rest => composeUpdates rest ∘ u

/-- A canonical normal-form reduction system `(C2)` on words over a finite generator set `U`
representing local transformations (`main.tex:1082-1093`). -/
structure LocalNormalFormSystem (N Alph : Type*) (U : Type*) where
  /-- Action of each local update generator on neighborhood configurations `N → Alph`. -/
  act : U → (N → Alph) → (N → Alph)
  /-- Normal-form reduction function `nf : U* → U*`. -/
  nf : List U → List U
  /-- Uniform normal-form length bound `q = O(1)` independent of `n, κ, ℓ`. -/
  maxLen : ℕ
  /-- Normal form induces the same composed transformation as the original word. -/
  nf_sound : ∀ w, composeUpdates ((nf w).map act) = composeUpdates (w.map act)
  /-- Every normal form has length at most `maxLen`. -/
  length_nf_le : ∀ w, (nf w).length ≤ maxLen

/-- `composeUpdates` is multiplicative with respect to list concatenation. -/
private lemma composeUpdates_append {α : Type*} (u v : List (α → α)) :
    composeUpdates (u ++ v) = composeUpdates v ∘ composeUpdates u := by
  induction u with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.cons_append, composeUpdates, ih]
    rfl

/-- **Finiteness diameter bound (unconditional under `(A1)`–`(A2)`)**: For a constant-size
neighborhood `N` (`|N| ≤ b`) and nonempty finite alphabet `Alph`, every word of local updates `w`
has a semantically equivalent reduced word `w'` (with the same composed transformation) of length
at most `(|Alph|^b)^(|Alph|^b)`, independent of `n, κ, ℓ`. -/
theorem finite_monoid_word_bound {N Alph : Type*} [Fintype N] [Fintype Alph] [Nonempty Alph]
    {b : ℕ} (hb : Fintype.card N ≤ b) (w : List ((N → Alph) → (N → Alph))) :
    ∃ w' : List ((N → Alph) → (N → Alph)),
      composeUpdates w' = composeUpdates w ∧
      w'.length ≤ ((Fintype.card Alph) ^ b) ^ ((Fintype.card Alph) ^ b) := by
  classical
  let M := (N → Alph) → (N → Alph)
  have hSpos : 0 < Fintype.card Alph := Fintype.card_pos
  have hcfg : Fintype.card (N → Alph) ≤ (Fintype.card Alph) ^ b := by
    rw [Fintype.card_fun]
    exact Nat.pow_le_pow_right hSpos hb
  have hcard : Fintype.card M ≤ ((Fintype.card Alph) ^ b) ^ ((Fintype.card Alph) ^ b) := by
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left hcfg _).trans
      (Nat.pow_le_pow_right (Nat.pow_pos hSpos) hcfg)
  have hshort : ∀ n : ℕ, ∀ u : List M, u.length = n →
      ∃ u' : List M, composeUpdates u' = composeUpdates u ∧ u'.length ≤ Fintype.card M := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hu
      by_cases hle : u.length ≤ Fintype.card M
      · exact ⟨u, rfl, hle⟩
      · have hlt : Fintype.card M < Fintype.card (Fin (u.length + 1)) := by
          rw [Fintype.card_fin]; omega
        obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
          (fun k : Fin (u.length + 1) ↦ composeUpdates (u.take k.1)) hlt
        have hlt_ij : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt.1 (Fin.val_ne_of_ne hij)
        rcases hlt_ij with h1 | h1
        · let u₁ : List M := u.take i.1 ++ u.drop j.1
          have hlen1 : u₁.length < n := by
            have hjle : j.1 ≤ u.length := Nat.le_of_lt_succ j.2
            have hile : i.1 ≤ u.length := le_trans h1.le hjle
            simp only [u₁, List.length_append, List.length_take, List.length_drop,
              Nat.min_eq_left hile]
            omega
          have hcomp : composeUpdates u₁ = composeUpdates u := by
            calc composeUpdates u₁
                = composeUpdates (u.drop j.1) ∘ composeUpdates (u.take i.1) :=
                    composeUpdates_append _ _
              _ = composeUpdates (u.drop j.1) ∘ composeUpdates (u.take j.1) := by rw [heq]
              _ = composeUpdates (u.take j.1 ++ u.drop j.1) := (composeUpdates_append _ _).symm
              _ = composeUpdates u := by rw [List.take_append_drop]
          obtain ⟨u', hu'eq, hu'len⟩ := ih u₁.length hlen1 u₁ rfl
          exact ⟨u', hu'eq.trans hcomp, hu'len⟩
        · let u₁ : List M := u.take j.1 ++ u.drop i.1
          have hlen1 : u₁.length < n := by
            have hile : i.1 ≤ u.length := Nat.le_of_lt_succ i.2
            have hjle : j.1 ≤ u.length := le_trans h1.le hile
            simp only [u₁, List.length_append, List.length_take, List.length_drop,
              Nat.min_eq_left hjle]
            omega
          have hcomp : composeUpdates u₁ = composeUpdates u := by
            calc composeUpdates u₁
                = composeUpdates (u.drop i.1) ∘ composeUpdates (u.take j.1) :=
                    composeUpdates_append _ _
              _ = composeUpdates (u.drop i.1) ∘ composeUpdates (u.take i.1) := by rw [← heq]
              _ = composeUpdates (u.take i.1 ++ u.drop i.1) := (composeUpdates_append _ _).symm
              _ = composeUpdates u := by rw [List.take_append_drop]
          obtain ⟨u', hu'eq, hu'len⟩ := ih u₁.length hlen1 u₁ rfl
          exact ⟨u', hu'eq.trans hcomp, hu'len⟩
  obtain ⟨w', hw'eq, hw'len⟩ := hshort w.length w rfl
  exact ⟨w', hw'eq, hw'len.trans hcard⟩

/-- **Lemma (`lem:constant-local-change-budget`, `main.tex:1041-1119`)**: Under `(A1)` and `(C2)`,
for every local update word `w`, reducing to its canonical normal form `sys.nf w` yields at most
`sys.maxLen` (`= q = O(1)`) local type changes at every live interface `i`. -/
theorem constant_local_change_budget {N Alph U : Type*} [DecidableEq Alph]
    (sys : LocalNormalFormSystem N Alph U) (i : N) (init : N → Alph) (w : List U) :
    localTypeChanges i init ((sys.nf w).map sys.act) ≤ sys.maxLen := by
  calc localTypeChanges i init ((sys.nf w).map sys.act)
      ≤ ((sys.nf w).map sys.act).length := localTypeChanges_le_length i init _
    _ = (sys.nf w).length := List.length_map _
    _ ≤ sys.maxLen := sys.length_nf_le w

/-! ### Lemmas `lem:profile-compression-removes-kappa`, `cor:poly-many-profiles`, and
`lem:constant-type-profile-bound` (`main.tex:1125-1281`) -/

/-- Bijection between exact-mass profile histograms and multisets of size `R` over
`Alph^{≤ q}`. -/
noncomputable def exactProfileEquivSym (Alph : Type*) [Fintype Alph] [DecidableEq Alph]
    (q R : ℕ) : ExactProfileHistogram Alph q R ≃ Sym (WordLe Alph q) R where
  toFun h :=
    ⟨Finset.univ.sum fun σ : WordLe Alph q ↦ Multiset.replicate (h.count σ) σ, by
      simp [Multiset.card_sum, h.total_eq]⟩
  invFun m :=
    ⟨fun σ ↦ m.1.count σ, by
      have hsum : ∑ σ : WordLe Alph q, m.1.count σ = m.1.card := by
        rw [← Multiset.toFinset_sum_count_eq m.1]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ ↦ ?_
        exact Multiset.count_eq_zero.2 (by simpa using hσ)
      exact hsum.trans m.2⟩
  left_inv h := by
    ext σ
    change (Finset.univ.sum fun τ : WordLe Alph q ↦ Multiset.replicate (h.count τ) τ).count σ =
      h.count σ
    rw [Multiset.count_sum', Finset.sum_eq_single σ]
    · simp
    · intro τ _ hτσ
      rw [Multiset.count_replicate]
      exact ite_eq_right fun heq ↦ hτσ heq
    · intro hσ; exact (hσ (Finset.mem_univ σ)).elim
  right_inv m := by
    apply Subtype.ext
    rw [Multiset.ext]
    intro σ
    rw [Multiset.count_sum', Finset.sum_eq_single σ]
    · simp
    · intro τ _ hτσ
      rw [Multiset.count_replicate]
      exact ite_eq_right fun heq ↦ hτσ heq
    · intro hσ; exact (hσ (Finset.mem_univ σ)).elim

noncomputable instance {Alph : Type*} [Fintype Alph] [DecidableEq Alph] (q R : ℕ) :
    Fintype (ExactProfileHistogram Alph q R) :=
  Fintype.ofEquiv _ (exactProfileEquivSym Alph q R).symm

/-- Bijection between bounded-mass profile histograms (`∑ h ≤ R`) and
`Sym (Option (WordLe Alph q)) R`. -/
noncomputable def profileEquivSym (Alph : Type*) [Fintype Alph] [DecidableEq Alph] (q R : ℕ) :
    ProfileHistogram Alph q R ≃ Sym (Option (WordLe Alph q)) R where
  toFun h :=
    ⟨(Finset.univ.sum fun σ : WordLe Alph q ↦ Multiset.replicate (h.count σ) (some σ)) +
      Multiset.replicate (R - ∑ σ : WordLe Alph q, h.count σ) none, by
      have hcard : ((Finset.univ.sum fun σ : WordLe Alph q ↦
          Multiset.replicate (h.count σ) (some σ)) +
          Multiset.replicate (R - ∑ σ : WordLe Alph q, h.count σ) none).card =
          (∑ σ : WordLe Alph q, h.count σ) + (R - ∑ σ : WordLe Alph q, h.count σ) := by
        simp [Multiset.card_sum]
      rw [hcard]
      exact Nat.add_sub_of_le h.total_le⟩
  invFun m :=
    ⟨fun σ ↦ m.1.count (some σ), by
      have htot : m.1.count none + ∑ σ : WordLe Alph q, m.1.count (some σ) = R := by
        have hsum : ∑ x : Option (WordLe Alph q), m.1.count x = m.1.card := by
          rw [← Multiset.toFinset_sum_count_eq m.1]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
          exact Multiset.count_eq_zero.2 (by simpa using hy)
        rw [Fintype.sum_option] at hsum
        exact hsum.trans m.2
      omega⟩
  left_inv h := by
    ext σ
    change ((Finset.univ.sum fun τ : WordLe Alph q ↦ Multiset.replicate (h.count τ) (some τ)) +
        Multiset.replicate (R - ∑ τ : WordLe Alph q, h.count τ) none).count (some σ) = h.count σ
    rw [Multiset.count_add, Multiset.count_replicate,
      ite_eq_right (fun hne ↦ (Option.some_ne_none σ hne.symm).elim), add_zero,
      Multiset.count_sum', Finset.sum_eq_single σ]
    · simp
    · intro τ _ hτσ
      rw [Multiset.count_replicate]
      exact ite_eq_right fun heq ↦ hτσ (Option.some_injective _ heq)
    · intro hσ; exact (hσ (Finset.mem_univ σ)).elim
  right_inv m := by
    apply Subtype.ext
    rw [Multiset.ext]
    intro x
    cases x with
    | some σ =>
      rw [Multiset.count_add, Multiset.count_replicate,
        ite_eq_right (fun hne ↦ (Option.some_ne_none σ hne.symm).elim), add_zero,
        Multiset.count_sum', Finset.sum_eq_single σ]
      · simp
      · intro τ _ hτσ
        rw [Multiset.count_replicate]
        exact ite_eq_right fun heq ↦ hτσ (Option.some_injective _ heq)
      · intro hσ; exact (hσ (Finset.mem_univ σ)).elim
    | none =>
      have htot : m.1.count none + ∑ σ : WordLe Alph q, m.1.count (some σ) = R := by
        have hsum : ∑ y : Option (WordLe Alph q), m.1.count y = m.1.card := by
          rw [← Multiset.toFinset_sum_count_eq m.1]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
          exact Multiset.count_eq_zero.2 (by simpa using hy)
        rw [Fintype.sum_option] at hsum
        exact hsum.trans m.2
      have hsum0 : (∑ σ : WordLe Alph q,
          Multiset.count none (Multiset.replicate (m.1.count (some σ)) (some σ))) = 0 := by
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        rw [Multiset.count_replicate]
        exact ite_eq_right fun hne ↦ (Option.some_ne_none σ hne).elim
      rw [Multiset.count_add, Multiset.count_sum', hsum0, zero_add, Multiset.count_replicate_self]
      dsimp only
      omega

noncomputable instance {Alph : Type*} [Fintype Alph] [DecidableEq Alph] (q R : ℕ) :
    Fintype (ProfileHistogram Alph q R) :=
  Fintype.ofEquiv _ (profileEquivSym Alph q R).symm

/-- Exact stars-and-bars count of exact-mass profile histograms:
`choose(R + S' - 1, S' - 1)` (`main.tex:1146`). -/
theorem card_exactProfileHistogram (Alph : Type*) [Fintype Alph] [DecidableEq Alph] (q R : ℕ) :
    Fintype.card (ExactProfileHistogram Alph q R) =
      (R + Fintype.card (WordLe Alph q) - 1).choose (Fintype.card (WordLe Alph q) - 1) := by
  have hpos := one_le_card_wordLe Alph q
  rw [Fintype.card_congr (exactProfileEquivSym Alph q R), Sym.card_sym_eq_choose]
  have hEq : Fintype.card (WordLe Alph q) + R - 1 = R + Fintype.card (WordLe Alph q) - 1 := by
    omega
  rw [hEq, ← Nat.choose_symm (by omega : R ≤ R + Fintype.card (WordLe Alph q) - 1)]
  congr 1
  omega

/-- Exact stars-and-bars count of bounded-mass profile histograms: `choose(R + S', S')`. -/
theorem card_profileHistogram (Alph : Type*) [Fintype Alph] [DecidableEq Alph] (q R : ℕ) :
    Fintype.card (ProfileHistogram Alph q R) =
      (R + Fintype.card (WordLe Alph q)).choose (Fintype.card (WordLe Alph q)) := by
  rw [Fintype.card_congr (profileEquivSym Alph q R), Sym.card_sym_eq_choose, Fintype.card_option]
  have hEq : Fintype.card (WordLe Alph q) + 1 + R - 1 = R + Fintype.card (WordLe Alph q) := by
    omega
  rw [hEq, ← Nat.choose_symm (by omega : R ≤ R + Fintype.card (WordLe Alph q))]
  congr 1
  omega

/-- Elementary polynomial upper bound `choose(R + k, k) ≤ (R + 1) ^ k`. -/
theorem choose_add_le_succ_pow (R k : ℕ) : (R + k).choose k ≤ (R + 1) ^ k := by
  induction k generalizing R with
  | zero => simp
  | succ k ih =>
    have hmul : (k + 1) * (R + (k + 1)).choose (k + 1) = (R + k + 1) * (R + k).choose k := by
      have h := Nat.add_one_mul_choose_eq (R + k) k
      simpa [add_assoc, mul_comm] using h.symm
    have hle1 : (R + k + 1) ≤ (k + 1) * (R + 1) := by nlinarith
    have hle2 : (k + 1) * (R + (k + 1)).choose (k + 1) ≤ (k + 1) * (R + 1) ^ (k + 1) := by
      calc (k + 1) * (R + (k + 1)).choose (k + 1)
          = (R + k + 1) * (R + k).choose k := hmul
        _ ≤ ((k + 1) * (R + 1)) * (R + 1) ^ k := Nat.mul_le_mul hle1 (ih R)
        _ = (k + 1) * (R + 1) ^ (k + 1) := by rw [pow_succ']; ring
    exact Nat.le_of_mul_le_mul_left hle2 (Nat.succ_pos k)

/-- **Lemma (`lem:profile-compression-removes-kappa`, `main.tex:1125-1151`)**: The number of
realizable interface-anonymous profiles with `R` live interfaces satisfies
`|H| ≤ choose(R + S' - 1, S' - 1) ≤ (R + 1) ^ (S' - 1)`, independent of `κ`. -/
theorem profile_compression_removes_kappa (Alph : Type*) [Fintype Alph]
    (q R : ℕ) (H : Finset (ExactProfileHistogram Alph q R)) :
    H.card ≤ (R + Fintype.card (WordLe Alph q) - 1).choose (Fintype.card (WordLe Alph q) - 1) ∧
    (R + Fintype.card (WordLe Alph q) - 1).choose (Fintype.card (WordLe Alph q) - 1) ≤
      (R + 1) ^ (Fintype.card (WordLe Alph q) - 1) := by
  classical
  have hpos := one_le_card_wordLe Alph q
  refine ⟨(Finset.card_le_univ H).trans_eq (card_exactProfileHistogram Alph q R), ?_⟩
  have hEq : R + Fintype.card (WordLe Alph q) - 1 = R + (Fintype.card (WordLe Alph q) - 1) := by
    omega
  rw [hEq]
  exact choose_add_le_succ_pow R (Fintype.card (WordLe Alph q) - 1)

/-- **Corollary (`cor:poly-many-profiles`, `main.tex:1184-1189`)**: The set `H` of realizable
interface-anonymous profiles has cardinality at most `(R + 1) ^ S'` (`= R^{O(1)}`), independent of
the window length `κ`. -/
theorem poly_many_profiles (Alph : Type*) [Fintype Alph] (q R : ℕ)
    (H : Finset (ProfileHistogram Alph q R)) :
    H.card ≤ (R + 1) ^ Fintype.card (WordLe Alph q) := by
  classical
  exact ((Finset.card_le_univ H).trans_eq (card_profileHistogram Alph q R)).trans
    (choose_add_le_succ_pow R (Fintype.card (WordLe Alph q)))

/-- **Lemma (`lem:constant-type-profile-bound`, `main.tex:1195-1212`)**: For all `q, R : ℕ`,
the number of realizable exact-mass profiles is at most `choose(q * R + S', S') ≤ (q * R + 1)^S'`,
independent of `κ`. -/
theorem constant_type_profile_bound (Alph : Type*) [Fintype Alph] (q R : ℕ)
    (H : Finset (ExactProfileHistogram Alph q R)) :
    H.card ≤ (q * R + Fintype.card (WordLe Alph q)).choose (Fintype.card (WordLe Alph q)) ∧
    (q * R + Fintype.card (WordLe Alph q)).choose (Fintype.card (WordLe Alph q)) ≤
      (q * R + 1) ^ Fintype.card (WordLe Alph q) := by
  classical
  have hpos := one_le_card_wordLe Alph q
  refine ⟨?_, choose_add_le_succ_pow (q * R) (Fintype.card (WordLe Alph q))⟩
  have h1 := (profile_compression_removes_kappa Alph q R H).1
  refine h1.trans ?_
  by_cases hq : q = 0
  · subst hq
    have hS1 : Fintype.card (WordLe Alph 0) = 1 := by
      rw [card_wordLe]
      simp
    simp [hS1]
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 hq
    have hRq : R ≤ q * R := Nat.le_mul_of_pos_left R hq1
    set S' := Fintype.card (WordLe Alph q)
    have hstep1 : (R + S' - 1).choose (S' - 1) ≤ (q * R + S' - 1).choose (S' - 1) :=
      Nat.choose_le_choose _ (by omega)
    have hstep2 : (q * R + S' - 1).choose (S' - 1) ≤ (q * R + S').choose S' := by
      have hle : (q * R + S' - 1).choose (S' - 1) ≤
          (q * R + S' - 1 + 1).choose (S' - 1 + 1) := by
        rw [Nat.choose_succ_succ]
        exact Nat.le_add_right _ _
      have hEq1 : q * R + S' - 1 + 1 = q * R + S' := by omega
      have hEq2 : S' - 1 + 1 = S' := by omega
      rwa [hEq1, hEq2] at hle
    exact hstep1.trans hstep2

/-! ### Lemma `lem:monomial-coordinate-budget` (`main.tex:1286-1376`) -/

/-- Elementary natural-number bound `n.choose j ≤ n ^ j`. -/
theorem choose_le_pow_nat (n j : ℕ) : n.choose j ≤ n ^ j := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow _ _)

/-- Exact combinatorial bound for the number of multilinear shift monomials of degree at most `ℓ`
(`main.tex:1312-1318`). -/
theorem sum_choose_le_mul_pow {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) :
    ∑ j ∈ Finset.range (ℓ + 1), n.choose j ≤ (ℓ + 1) * n ^ ℓ := by
  calc ∑ j ∈ Finset.range (ℓ + 1), n.choose j
      ≤ ∑ _j ∈ Finset.range (ℓ + 1), n ^ ℓ := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjle : j ≤ ℓ := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
        exact (choose_le_pow_nat n j).trans (Nat.pow_le_pow_right hn hjle)
    _ = (ℓ + 1) * n ^ ℓ := by simp

/-- Exact monomial/coordinate choice budget (`main.tex:1360-1366`):
`|M_{≤ ℓ}| · choose(n, κ) · B^κ ≤ (ℓ + 1) · B^κ · n^{κ + ℓ}`. -/
theorem monomial_coordinate_budget_exact {n : ℕ} (hn : 1 ≤ n) (κ ℓ B : ℕ) :
    (∑ j ∈ Finset.range (ℓ + 1), n.choose j) * (n.choose κ * B ^ κ) ≤
      (ℓ + 1) * B ^ κ * n ^ (κ + ℓ) := by
  have h1 := sum_choose_le_mul_pow hn ℓ
  have h2 : n.choose κ ≤ n ^ κ := choose_le_pow_nat n κ
  calc (∑ j ∈ Finset.range (ℓ + 1), n.choose j) * (n.choose κ * B ^ κ)
      ≤ ((ℓ + 1) * n ^ ℓ) * (n ^ κ * B ^ κ) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h2)
    _ = (ℓ + 1) * B ^ κ * (n ^ κ * n ^ ℓ) := by ring
    _ = (ℓ + 1) * B ^ κ * n ^ (κ + ℓ) := by rw [← pow_add]

/-- **Lemma (`lem:monomial-coordinate-budget`, `main.tex:1286-1292`)**: Under `(A1)` (local
coordinate multiplicity `B = O(1)`) and the logarithmic regime `κ, ℓ = O(log n)` (standing
assumption `(A4)`), the number of admissible monomial/coordinate choices per profile is at most
`n ^ (A * log n)` for all `n ≥ 3`. -/
theorem monomial_coordinate_budget {B : ℕ} {C_κ C_ℓ : ℝ} (hCκ : 0 ≤ C_κ) (hCℓ : 0 ≤ C_ℓ)
    (κ ℓ : ℕ → ℕ)
    (hκ : ∀ n ≥ 3, (κ n : ℝ) ≤ C_κ * Real.log (n : ℝ))
    (hℓ : ∀ n ≥ 3, (ℓ n : ℝ) ≤ C_ℓ * Real.log (n : ℝ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n ≥ 3,
      ((∑ j ∈ Finset.range (ℓ n + 1), n.choose j) * (n.choose (κ n) * B ^ (κ n)) : ℝ) ≤
        (n : ℝ) ^ (A * Real.log (n : ℝ)) := by
  let A : ℝ := C_ℓ + 1 + C_κ * ((B : ℝ) + 1) + (C_κ + C_ℓ)
  refine ⟨A, by positivity, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) :=
      (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans hn_ge3
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hnat : ((∑ j ∈ Finset.range (ℓ n + 1), n.choose j) *
      (n.choose (κ n) * B ^ (κ n)) : ℝ) ≤
      (((ℓ n : ℝ) + 1) * ((B : ℝ) + 1) ^ (κ n)) * (n : ℝ) ^ (κ n + ℓ n) := by
    have h0 := monomial_coordinate_budget_exact hn1 (κ n) (ℓ n) B
    have h0r : ((∑ j ∈ Finset.range (ℓ n + 1), n.choose j) *
        (n.choose (κ n) * B ^ (κ n)) : ℝ) ≤
        ((ℓ n : ℝ) + 1) * (B : ℝ) ^ (κ n) * (n : ℝ) ^ (κ n + ℓ n) := by
      exact_mod_cast h0
    have hB : (B : ℝ) ^ (κ n) ≤ ((B : ℝ) + 1) ^ (κ n) := by
      gcongr
      linarith
    calc ((∑ j ∈ Finset.range (ℓ n + 1), n.choose j) * (n.choose (κ n) * B ^ (κ n)) : ℝ)
        ≤ ((ℓ n : ℝ) + 1) * (B : ℝ) ^ (κ n) * (n : ℝ) ^ (κ n + ℓ n) := h0r
      _ ≤ (((ℓ n : ℝ) + 1) * ((B : ℝ) + 1) ^ (κ n)) * (n : ℝ) ^ (κ n + ℓ n) := by
          gcongr
  have h1 : (ℓ n : ℝ) + 1 ≤ (n : ℝ) ^ ((C_ℓ + 1) * Real.log (n : ℝ)) := by
    have hl := hℓ n hn
    have hle1 : (ℓ n : ℝ) + 1 ≤ (C_ℓ + 1) * Real.log (n : ℝ) := by nlinarith
    have hle2 : (C_ℓ + 1) * Real.log (n : ℝ) ≤ Real.exp ((C_ℓ + 1) * Real.log (n : ℝ)) :=
      (Real.add_one_le_exp _).trans' (by linarith)
    have hle3 : Real.exp ((C_ℓ + 1) * Real.log (n : ℝ)) ≤
        (n : ℝ) ^ ((C_ℓ + 1) * Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]
      exact Real.exp_le_exp.2 (by nlinarith)
    exact (hle1.trans hle2).trans hle3
  have h2 : ((B : ℝ) + 1) ^ (κ n) ≤ (n : ℝ) ^ (C_κ * ((B : ℝ) + 1) * Real.log (n : ℝ)) := by
    have hBbase : (B : ℝ) + 1 ≤ (n : ℝ) ^ ((B : ℝ) + 1) := by
      have he1 : (B : ℝ) + 1 ≤ Real.exp ((B : ℝ) + 1) :=
        (Real.add_one_le_exp _).trans' (by linarith)
      have he2 : Real.exp ((B : ℝ) + 1) ≤ (n : ℝ) ^ ((B : ℝ) + 1) := by
        rw [Real.rpow_def_of_pos hn_pos]
        exact Real.exp_le_exp.2 (by nlinarith)
      exact he1.trans he2
    rw [← Real.rpow_natCast]
    calc ((B : ℝ) + 1) ^ (κ n : ℝ)
        ≤ ((n : ℝ) ^ ((B : ℝ) + 1)) ^ (κ n : ℝ) :=
          Real.rpow_le_rpow (by positivity) hBbase (by positivity)
      _ = (n : ℝ) ^ (((B : ℝ) + 1) * (κ n : ℝ)) := (Real.rpow_mul hn_pos.le _ _).symm
      _ ≤ (n : ℝ) ^ (C_κ * ((B : ℝ) + 1) * Real.log (n : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          have hκn := hκ n hn
          nlinarith
  have h3 : (n : ℝ) ^ (κ n + ℓ n) ≤ (n : ℝ) ^ ((C_κ + C_ℓ) * Real.log (n : ℝ)) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have hκn := hκ n hn
    have hℓn := hℓ n hn
    push_cast
    linarith
  calc ((∑ j ∈ Finset.range (ℓ n + 1), n.choose j) * (n.choose (κ n) * B ^ (κ n)) : ℝ)
      ≤ (((ℓ n : ℝ) + 1) * ((B : ℝ) + 1) ^ (κ n)) * (n : ℝ) ^ (κ n + ℓ n) := hnat
    _ ≤ ((n : ℝ) ^ ((C_ℓ + 1) * Real.log (n : ℝ)) *
          (n : ℝ) ^ (C_κ * ((B : ℝ) + 1) * Real.log (n : ℝ))) *
          (n : ℝ) ^ ((C_κ + C_ℓ) * Real.log (n : ℝ)) := by
        gcongr
    _ = (n : ℝ) ^ (((C_ℓ + 1) * Real.log (n : ℝ) +
          C_κ * ((B : ℝ) + 1) * Real.log (n : ℝ)) + (C_κ + C_ℓ) * Real.log (n : ℝ)) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    _ = (n : ℝ) ^ (A * Real.log (n : ℝ)) := by
        congr 1; simp only [A]; ring

/-! ### Lemma `lem:counting-kappa-step-profiles` (`main.tex:1386-1440`) -/

/-- A single-step profile transition affecting at most `b` of `R` live interfaces and assigning a
new local state in `Alph` to each affected interface (`main.tex:1413-1417`). -/
@[ext] structure SingleStepUpdate (R : ℕ) (Alph : Type*) (b : ℕ) where
  /-- Subset of affected live interfaces. -/
  affected : Finset (Fin R)
  /-- Bounded interaction per step `(A1')`: `|affected| ≤ b`. -/
  card_le : affected.card ≤ b
  /-- Updated local type assigned to each affected interface. -/
  update : affected → Alph

/-- Equivalence between `SingleStepUpdate R Alph b` and a dependent sigma type over subsets of size
at most `b`. -/
def singleStepUpdateEquiv (R : ℕ) (Alph : Type*) (b : ℕ) :
    SingleStepUpdate R Alph b ≃ Σ S : { S : Finset (Fin R) // S.card ≤ b }, S.1 → Alph where
  toFun u := ⟨⟨u.affected, u.card_le⟩, u.update⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {R : ℕ} {Alph : Type*} [Fintype Alph] {b : ℕ} : Fintype (SingleStepUpdate R Alph b) :=
  Fintype.ofEquiv _ (singleStepUpdateEquiv R Alph b).symm

/-- Exact combinatorial upper bound on the number of single-step profile transitions
(`main.tex:1418-1423`). -/
theorem card_singleStepUpdate_le (R : ℕ) (Alph : Type*) [Fintype Alph] (b : ℕ) :
    Fintype.card (SingleStepUpdate R Alph b) ≤
      (b + 1) * ((R + 1) * (Fintype.card Alph + 1)) ^ b := by
  rw [Fintype.card_congr (singleStepUpdateEquiv R Alph b), Fintype.card_sigma]
  have h1 : ∀ S : { S : Finset (Fin R) // S.card ≤ b },
      Fintype.card (S.1 → Alph) ≤ (Fintype.card Alph + 1) ^ b := fun S ↦ by
    rw [Fintype.card_fun, Fintype.card_coe]
    calc (Fintype.card Alph) ^ S.1.card
        ≤ (Fintype.card Alph + 1) ^ S.1.card := Nat.pow_le_pow_left (Nat.le_succ _) _
      _ ≤ (Fintype.card Alph + 1) ^ b := Nat.pow_le_pow_right (Nat.succ_pos _) S.2
  have h2 : Fintype.card { S : Finset (Fin R) // S.card ≤ b } ≤ (b + 1) * (R + 1) ^ b := by
    rw [card_mlBasisIdx b, Fintype.card_fin]
    calc ∑ j ∈ Finset.range (b + 1), R.choose j
        ≤ ∑ j ∈ Finset.range (b + 1), (R + 1).choose j :=
          Finset.sum_le_sum fun j _ ↦ Nat.choose_le_choose j (Nat.le_succ R)
      _ ≤ (b + 1) * (R + 1) ^ b := sum_choose_le_mul_pow (Nat.succ_pos R) b
  calc ∑ S : { S : Finset (Fin R) // S.card ≤ b }, Fintype.card (S.1 → Alph)
      ≤ ∑ _S : { S : Finset (Fin R) // S.card ≤ b }, (Fintype.card Alph + 1) ^ b :=
        Finset.sum_le_sum fun S _ ↦ h1 S
    _ = Fintype.card { S : Finset (Fin R) // S.card ≤ b } * (Fintype.card Alph + 1) ^ b := by simp
    _ ≤ ((b + 1) * (R + 1) ^ b) * (Fintype.card Alph + 1) ^ b := Nat.mul_le_mul_right _ h2
    _ = (b + 1) * ((R + 1) * (Fintype.card Alph + 1)) ^ b := by rw [mul_pow]; ring

/-- **Lemma (`lem:counting-kappa-step-profiles`, `main.tex:1386-1400`)**: Under `(A1)`–`(A3)`,
`(C1)`–`(C2)`, and `(A1')`, the number of `κ`-step profile transition sequences satisfies
`|H| ≤ (log n) ^ (A * κ)` for all `n ≥ 8`. -/
theorem counting_kappa_step_profiles (Alph : Type*) [Fintype Alph] {b c : ℕ} {C : ℝ} (hC : 1 ≤ C)
    (R κ : ℕ → ℕ)
    (hR : ∀ n ≥ 8, (R n : ℝ) ≤ C * (Real.log (n : ℝ)) ^ c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n ≥ 8,
      (Fintype.card (Fin (κ n) → SingleStepUpdate (R n) Alph b) : ℝ) ≤
        (Real.log (n : ℝ)) ^ (A * (κ n : ℝ)) := by
  let M : ℝ := ((b : ℝ) + 1) * ((C + 1) * ((Fintype.card Alph : ℝ) + 1)) ^ b
  let A : ℝ := (b * c : ℝ) + 2 * M
  refine ⟨A, by positivity, fun n hn ↦ ?_⟩
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    have he2 : Real.exp 2 ≤ (n : ℝ) := by
      have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h2 : Real.exp 1 ≤ (2.72 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
      have h8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Real.exp_pos 1]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) he2
  have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hstep : (Fintype.card (SingleStepUpdate (R n) Alph b) : ℝ) ≤ (Real.log (n : ℝ)) ^ A := by
    have h0 : (Fintype.card (SingleStepUpdate (R n) Alph b) : ℝ) ≤
        ((b : ℝ) + 1) * (((R n : ℝ) + 1) * ((Fintype.card Alph : ℝ) + 1)) ^ b := by
      exact_mod_cast card_singleStepUpdate_le (R n) Alph b
    have hR1 : (R n : ℝ) + 1 ≤ (C + 1) * (Real.log (n : ℝ)) ^ c := by
      have h1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ c := one_le_pow₀ (by linarith)
      have hRn := hR n hn
      nlinarith
    have hM_le : M ≤ (Real.log (n : ℝ)) ^ (2 * M) := by
      have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have h := Real.log_two_gt_d9
        linarith
      have hlogx : (1 : ℝ) / 2 ≤ Real.log (Real.log (n : ℝ)) :=
        hlog2.trans (Real.log_le_log (by norm_num) hlog_ge2)
      have h1 : M ≤ Real.exp M := (Real.add_one_le_exp M).trans' (by linarith)
      have h2 : Real.exp M ≤ (Real.log (n : ℝ)) ^ (2 * M) := by
        rw [Real.rpow_def_of_pos hlog_pos]
        exact Real.exp_le_exp.2 (by nlinarith [show 0 ≤ M by positivity])
      exact h1.trans h2
    calc (Fintype.card (SingleStepUpdate (R n) Alph b) : ℝ)
        ≤ ((b : ℝ) + 1) * (((R n : ℝ) + 1) * ((Fintype.card Alph : ℝ) + 1)) ^ b := h0
      _ ≤ ((b : ℝ) + 1) * (((C + 1) * (Real.log (n : ℝ)) ^ c) *
            ((Fintype.card Alph : ℝ) + 1)) ^ b := by gcongr
      _ = M * ((Real.log (n : ℝ)) ^ c) ^ b := by
          simp only [M]
          rw [mul_right_comm (C + 1), mul_pow, mul_assoc]
      _ = M * (Real.log (n : ℝ)) ^ (b * c : ℝ) := by
          rw [← pow_mul, mul_comm c b, ← Real.rpow_natCast]
          norm_cast
      _ ≤ (Real.log (n : ℝ)) ^ (2 * M) * (Real.log (n : ℝ)) ^ (b * c : ℝ) :=
          mul_le_mul_of_nonneg_right hM_le (by positivity)
      _ = (Real.log (n : ℝ)) ^ (2 * M + (b * c : ℝ)) := (Real.rpow_add hlog_pos _ _).symm
      _ = (Real.log (n : ℝ)) ^ A := by congr 1; simp only [A]; ring
  rw [Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [← Real.rpow_natCast]
  calc (Fintype.card (SingleStepUpdate (R n) Alph b) : ℝ) ^ (κ n : ℝ)
      ≤ ((Real.log (n : ℝ)) ^ A) ^ (κ n : ℝ) :=
        Real.rpow_le_rpow (by positivity) hstep (by positivity)
    _ = (Real.log (n : ℝ)) ^ (A * (κ n : ℝ)) := (Real.rpow_mul hlog_pos.le _ _).symm

/-- Asymptotic conversion (`main.tex:1432-1437`): when `κ = O(log n)`,
`(log n) ^ (A * κ) ≤ exp (A * C_κ * log n * log (log n))`. -/
theorem log_rpow_kappa_le_exp_log_loglog {A C_κ : ℝ} (hA : 0 ≤ A)
    {n κ : ℕ} (hn : 3 ≤ n) (hκ : (κ : ℝ) ≤ C_κ * Real.log (n : ℝ)) :
    (Real.log (n : ℝ)) ^ (A * (κ : ℝ)) ≤
      Real.exp (A * C_κ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) :=
      (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans hn_ge3
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hll_nonneg : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlog_ge1
  rw [Real.rpow_def_of_pos hlog_pos]
  refine Real.exp_le_exp.2 ?_
  have h1 : A * (κ : ℝ) ≤ A * (C_κ * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hκ hA
  have h2 := mul_le_mul_of_nonneg_left h1 hll_nonneg
  linarith

end Papers.arxiv_2512_20729
