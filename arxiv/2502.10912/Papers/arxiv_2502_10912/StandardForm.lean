/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Colarusso, Sam Evens, "Orbits on a
   product of two flags and a line and the Bruhat order, I", arXiv:2502.10912,
   https://arxiv.org/abs/2502.10912, DOI: https://doi.org/10.1016/j.jpaa.2025.108100. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10912.Magyar

/-!
# Flags in $i$-Standard Form and $S_i$-Orbit Representatives

Formalization of flags in $i$-standard form, distinctness of indices, existence and uniqueness
of a flag in $i$-standard form in every
$S_i$-orbit, the $i = n$ specialization, the bijection
with $i$-decorated permutations, and the Magyar-based proof
comparison from Colarusso--Evens (`arXiv:2502.10912`), over any field $K$.

## Main declarations

* `Papers.arxiv_2502_10912.hatVec`, `stdOrHatVec`, `flagOfMatrix`, `IsIStandardForm`,
  `StandardFlag`: hat vectors $\hat{e}_j = e_j + e_i$ and flags in $i$-standard form.
* `Papers.arxiv_2502_10912.deltaCycle`, `stdFlagOfDecoratedPerm`, `decoratedPermOfStdFlag`,
  `decoratedPermAtEquivStdFlag`: explicit bijection $\widehat{\Sigma}_n(i) \simeq \mathrm{Std}_i$
  via the cycle $\tau_\Delta$.
* `Papers.arxiv_2502_10912.existsUnique_isIStandardForm_in_stabOrbit`, `stdFlagEquivStabOrb`:
  existence and uniqueness of a flag in $i$-standard form in every $S_i$-orbit on
  $\mathrm{Fl}_n(K^n)$.
* `Papers.arxiv_2502_10912.isIStandardForm_last_iff`,
  `Papers.arxiv_2502_10912.existsUnique_isIStandardForm_in_topLeftBorelOrbit`: specialization
  at $i = \mathrm{last}$ to $B_{n-1}$-standard form.

## Source correspondence

Source file: `Sinew.tex` (`arXiv:2502.10912`, Section 3
`\label{s:reps}`):

* `\label{d:istd}`: `hatVec`, `stdOrHatVec`, `flagOfMatrix`, `IsIStandardForm`, `StandardFlag`.
* `\label{r.glstandard}`: `bijective_idx_of_isIStandardForm`, `StandardFlag.bijective_idx`.
* `\label{thm:istd}`, `\label{p:std}`: `stdFlagOfDecoratedPerm_mem_magyarStabOrb`,
  `stdFlagEquivStabOrb`, `existsUnique_isIStandardForm_in_stabOrbit`.
* `\label{r:usual}`: `isIStandardForm_last_iff`,
  `existsUnique_isIStandardForm_in_topLeftBorelOrbit`.
* `\label{r:combinatorial}`: `deltaCycle`, `stdFlagOfDecoratedPerm`, `decoratedPermOfStdFlag`,
  `decoratedPermAtEquivStdFlag`, `stdFlagEquivStabOrb_decoratedPermAtEquivStdFlag`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_10912

open Matrix Module Module.CompleteFlag

/-! ### Hat vectors, flags from matrices, and $i$-standard form -/

section HatVectorsAndDefinition
variable (K : Type*) [Field K] {n : ℕ}

/-- Definition `\label{d:istd}`(1): the hat vector $\hat{e}_j \coloneqq e_j + e_i \in K^n$. -/
def hatVec (i j : Fin n) : Fin n → K := Pi.single j (1 : K) + Pi.single i (1 : K)
/-- Coordinate evaluation of `hatVec`. -/
@[simp, grind =] theorem hatVec_apply (i j r : Fin n) :
    hatVec K i j r = (if r = j then (1 : K) else 0) + (if r = i then (1 : K) else 0) := by
  simp [hatVec, Pi.single_apply]
/-- Either the standard basis vector $e_j$ (`false`) or the hat vector $\hat{e}_j$ (`true`). -/
def stdOrHatVec (i j : Fin n) (isHat : Bool) : Fin n → K :=
  if isHat then hatVec K i j else Pi.single j (1 : K)
/-- Unfolding `stdOrHatVec` when `isHat = false`. -/
@[simp, grind =] theorem stdOrHatVec_false (i j : Fin n) :
    stdOrHatVec K i j false = Pi.single j (1 : K) := by rfl
/-- Unfolding `stdOrHatVec` when `isHat = true`. -/
@[simp, grind =] theorem stdOrHatVec_true (i j : Fin n) :
    stdOrHatVec K i j true = hatVec K i j := by rfl
/-- Complete flag $g \cdot \mathcal{E}$ spanned by the columns of $g$. -/
noncomputable def flagOfMatrix (g : GL (Fin n) K) : CompleteFlag K n (Fin n → K) :=
  g • stdCompleteFlag K n
/-- The $m$-th subspace of `flagOfMatrix K g` is the span of the first $m$ columns of $g$. -/
theorem flagOfMatrix_subspace (g : GL (Fin n) K) (m : Fin (n + 1)) :
    (flagOfMatrix K g).subspace m = Submodule.span K
      ((fun k : Fin n ↦ (g : Matrix (Fin n) (Fin n) K).col k) '' {k : Fin n | k.val < m.val}) := by
  rw [flagOfMatrix, smul_subspace, stdCompleteFlag_subspace, Module.Basis.flag,
    Submodule.map_span, ← Set.image_comp]; congr 1; ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply, Matrix.mulVecLin_apply,
    Pi.basisFun_apply, Matrix.mulVec_single_one]; rfl
/-- Membership in the $m$-th subspace of `flagOfMatrix K g` via the first $m$ columns of $g$. -/
theorem mem_flagOfMatrix_subspace_iff (g : GL (Fin n) K) (m : Fin (n + 1)) (v : Fin n → K) :
    v ∈ (flagOfMatrix K g).subspace m ↔ v ∈ Submodule.span K
      ((fun k : Fin n ↦ (g : Matrix (Fin n) (Fin n) K).col k) '' {k : Fin n | k.val < m.val}) := by
  rw [flagOfMatrix_subspace]
/-- Definition `\label{d:istd}`(2): a complete flag $F \in \mathrm{Fl}_n(K^n)$ is in
*$i$-standard form* if it is spanned sequentially by $v_0, \dots, v_{n-1}$, each $e_{j_k}$ or
$\hat{e}_{j_k}$ ($j_k < i$), with (a) $v_k = e_i$ for some $k$, (b) no hat vector after $e_i$, and
(c) strictly decreasing hat indices. -/
def IsIStandardForm (i : Fin n) (F : CompleteFlag K n (Fin n → K)) : Prop :=
  ∃ (idx : Fin n → Fin n) (isHat : Fin n → Bool),
    (∀ k, isHat k = true → idx k < i) ∧ (∃ k, idx k = i ∧ isHat k = false) ∧
    (∀ k ℓ, idx k = i → isHat k = false → k < ℓ → isHat ℓ = false) ∧
    (∀ ℓ k, ℓ < k → isHat ℓ = true → isHat k = true → idx k < idx ℓ) ∧
    (∀ m : Fin (n + 1), F.subspace m = Submodule.span K
      ((fun k : Fin n ↦ stdOrHatVec K i (idx k) (isHat k)) '' {k : Fin n | k.val < m.val}))
/-- Remark `\label{r.glstandard}`: in any $i$-standard flag, $k \mapsto j_k$ is bijective. -/
theorem bijective_idx_of_isIStandardForm {i : Fin n} {F : CompleteFlag K n (Fin n → K)}
    {idx : Fin n → Fin n} {isHat : Fin n → Bool}
    (hhat : ∀ k, isHat k = true → idx k < i) (hi : ∃ k, idx k = i ∧ isHat k = false)
    (hspan : ∀ m : Fin (n + 1), F.subspace m = Submodule.span K
      ((fun k : Fin n ↦ stdOrHatVec K i (idx k) (isHat k)) '' {k : Fin n | k.val < m.val})) :
    Function.Bijective idx := by
  let v : Fin n → Fin n → K := fun k ↦ stdOrHatVec K i (idx k) (isHat k)
  let L : (Fin n → K) →ₗ[K] (Fin n → K) := Matrix.mulVecLin (Matrix.of fun r k ↦ v k r)
  have hL (k : Fin n) : L (Pi.single k 1) = v k := by
    ext r; change (Matrix.of (fun r k ↦ v k r) *ᵥ Pi.single k 1) r = v k r
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.of_apply]
  have hrange : LinearMap.range L = ⊤ := by
    have hlast := F.subspace_last ▸ hspan (Fin.last n)
    rw [show v '' {k : Fin n | k.val < (Fin.last n).val} = Set.range v by ext y; simp] at hlast
    exact eq_top_iff.2 (hlast.le.trans (Submodule.span_le.2 fun _ ⟨k, hk⟩ ↦
      ⟨Pi.single k 1, (hL k).trans hk⟩))
  have hinjL : Function.Injective L := LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by
    have := LinearMap.finrank_range_add_finrank_ker L; rw [hrange, finrank_top] at this; omega))
  refine Finite.injective_iff_bijective.1 fun k₁ k₂ hidx ↦ by_contra fun hne ↦ by
    obtain ⟨k₀, hk₀_idx, hk₀_hat⟩ := hi
    have hsame (heq : isHat k₁ = isHat k₂) : False := by
      have h := congrFun (hinjL (show L (Pi.single k₁ 1) = L (Pi.single k₂ 1) by
        rw [hL, hL]; simp [v, hidx, heq])) k₁; simp [hne] at h
    have hdep (a b : Fin n) (hab : a ≠ b) (hab_idx : idx a = idx b)
        (ha : isHat a = true) (hb : isHat b = false) : False := by
      have h1 := congrFun (hinjL (show L (Pi.single a 1) = L (Pi.single b 1 + Pi.single k₀ 1) by
        rw [map_add, hL, hL, hL]; simp [v, ha, hb, hk₀_idx, hk₀_hat, hab_idx, hatVec])) a
      simp [hab, show a ≠ k₀ from fun h ↦ (hhat a ha).ne (h ▸ hk₀_idx)] at h1
    cases h1 : isHat k₁ <;> cases h2 : isHat k₂
    · exact hsame (h1.trans h2.symm)
    · exact hdep k₂ k₁ (Ne.symm hne) hidx.symm h2 h1
    · exact hdep k₁ k₂ hne hidx h1 h2
    · exact hsame (h1.trans h2.symm)

/-- Subtype of complete flags in $i$-standard form. -/
abbrev StandardFlag (i : Fin n) := {F : CompleteFlag K n (Fin n → K) // IsIStandardForm K i F}

private lemma max'_insert_hat_image {i : Fin n} {idx : Fin n → Fin n} {isHat : Fin n → Bool}
    (hhat : ∀ k, isHat k = true → idx k < i) :
    (insert i ((Finset.univ.filter fun k ↦ isHat k = true).image idx)).max'
      (Finset.insert_nonempty i _) = i :=
  (Finset.max'_eq_iff _ _ _).2 ⟨Finset.mem_insert_self i _, fun _ hj ↦
    (Finset.mem_insert.1 hj).elim (fun h ↦ h ▸ le_rfl) fun hj ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj; exact (hhat k (Finset.mem_filter.1 hk).2).le⟩

namespace StandardFlag
variable {K} {i : Fin n}
/-- The unique index function $k \mapsto j_k$ associated to a flag in $i$-standard form. -/
noncomputable def idx (F : StandardFlag K i) : Fin n → Fin n := Classical.choose F.2
/-- The unique hat-indicator function $k \mapsto \mathrm{isHat}_k$ of a standard flag. -/
noncomputable def isHat (F : StandardFlag K i) : Fin n → Bool :=
  Classical.choose (Classical.choose_spec F.2)
/-- Specification for `(F.idx, F.isHat)` of a flag in $i$-standard form. -/
theorem spec (F : StandardFlag K i) :
    (∀ k, F.isHat k = true → F.idx k < i) ∧ (∃ k, F.idx k = i ∧ F.isHat k = false) ∧
    (∀ k ℓ, F.idx k = i → F.isHat k = false → k < ℓ → F.isHat ℓ = false) ∧
    (∀ ℓ k, ℓ < k → F.isHat ℓ = true → F.isHat k = true → F.idx k < F.idx ℓ) ∧
    (∀ m : Fin (n + 1), F.1.subspace m = Submodule.span K
      ((fun k : Fin n ↦ stdOrHatVec K i (F.idx k) (F.isHat k)) '' {k : Fin n | k.val < m.val})) :=
  Classical.choose_spec (Classical.choose_spec F.2)
/-- Remark `\label{r.glstandard}`: `F.idx` is bijective on `Fin n`. -/
theorem bijective_idx (F : StandardFlag K i) : Function.Bijective F.idx :=
  bijective_idx_of_isIStandardForm K F.spec.1 F.spec.2.1 F.spec.2.2.2.2
/-- The permutation of `Fin n` given by `F.idx`. -/
noncomputable def perm (F : StandardFlag K i) := Equiv.ofBijective F.idx F.bijective_idx
/-- Application of `F.perm` equals `F.idx`. -/
@[simp, grind =] theorem perm_apply (F : StandardFlag K i) (k : Fin n) : F.perm k = F.idx k := by
  rfl
/-- The subset $\Delta_{\mathcal{F}} = \{i\} \cup \{\text{hat indices of }\mathcal{F}\}$. -/
noncomputable def delta (F : StandardFlag K i) : Finset (Fin n) :=
  insert i ((Finset.univ.filter fun k ↦ F.isHat k = true).image F.idx)
/-- `F.delta` is nonempty (it contains $i$). -/
theorem delta_nonempty (F : StandardFlag K i) : F.delta.Nonempty := Finset.insert_nonempty i _
/-- The maximum element of `F.delta` is $i$. -/
theorem delta_max' (F : StandardFlag K i) : F.delta.max' F.delta_nonempty = i :=
  max'_insert_hat_image F.spec.1
end StandardFlag
end HatVectorsAndDefinition

/-! ### The $k$-cycle $\tau_\Delta = (i, j_{k-1}, \dots, j_1)$ -/

section DeltaCycle
variable {n : ℕ}

/-- The $k$-cycle $\tau_\Delta = (i, j_{k-1}, \dots, j_1) \in \mathfrak{S}_n$ for nonempty
$\Delta \subseteq \mathrm{Fin}\,n$ with $\max(\Delta) = i$: sends $\min(\Delta) \mapsto i$, each
other $j \in \Delta$ to its immediate predecessor in $\Delta$, and fixes $m \notin \Delta$. -/
def deltaCycle (i : Fin n) (Δ : Finset (Fin n)) (hΔ : Δ.Nonempty) (hmax : Δ.max' hΔ = i) :
    Equiv.Perm (Fin n) where
  toFun j := if j ∈ Δ then
    if h : (Δ.filter (· < j)).Nonempty then (Δ.filter (· < j)).max' h else i else j
  invFun j := if j ∈ Δ then
    if h : (Δ.filter (j < ·)).Nonempty then (Δ.filter (j < ·)).min' h else Δ.min' hΔ else j
  left_inv j := by
    have hiΔ : i ∈ Δ := hmax ▸ Finset.max'_mem Δ hΔ; dsimp only; by_cases hj : j ∈ Δ
    · simp only [hj, ↓reduceIte]; by_cases hprev : (Δ.filter (· < j)).Nonempty
      · simp only [hprev, ↓reduceDIte]; let p := (Δ.filter (· < j)).max' hprev
        have hp : p ∈ Δ ∧ p < j := Finset.mem_filter.1 (Finset.max'_mem _ hprev)
        have hs : (Δ.filter (p < ·)).Nonempty := ⟨j, Finset.mem_filter.2 ⟨hj, hp.2⟩⟩
        change (if p ∈ Δ then if h : (Δ.filter (p < ·)).Nonempty then
          (Δ.filter (p < ·)).min' h else Δ.min' hΔ else p) = j
        simp only [hp.1, ↓reduceIte, hs, ↓reduceDIte]
        exact (Finset.min'_eq_iff _ _ _).2 ⟨Finset.mem_filter.2 ⟨hj, hp.2⟩, fun y hy ↦
          le_of_not_gt fun hlt ↦ not_lt_of_ge (Finset.le_max' (Δ.filter (· < j)) y
            (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy).1, hlt⟩)) (Finset.mem_filter.1 hy).2⟩
      · have hno : ¬ (Δ.filter (i < ·)).Nonempty := fun ⟨x, hx⟩ ↦ not_le_of_gt
          (Finset.mem_filter.1 hx).2 (hmax ▸ Finset.le_max' Δ x (Finset.mem_filter.1 hx).1)
        simp only [hprev, ↓reduceDIte, hiΔ, ↓reduceIte, hno]
        exact le_antisymm (Finset.min'_le Δ j hj) (le_of_not_gt fun hlt ↦
          hprev ⟨Δ.min' hΔ, Finset.mem_filter.2 ⟨Finset.min'_mem Δ hΔ, hlt⟩⟩)
    · simp [hj]
  right_inv j := by
    have hiΔ : i ∈ Δ := hmax ▸ Finset.max'_mem Δ hΔ; dsimp only; by_cases hj : j ∈ Δ
    · simp only [hj, ↓reduceIte]; by_cases hsucc : (Δ.filter (j < ·)).Nonempty
      · simp only [hsucc, ↓reduceDIte]; let q := (Δ.filter (j < ·)).min' hsucc
        have hq : q ∈ Δ ∧ j < q := Finset.mem_filter.1 (Finset.min'_mem _ hsucc)
        have hp : (Δ.filter (· < q)).Nonempty := ⟨j, Finset.mem_filter.2 ⟨hj, hq.2⟩⟩
        change (if q ∈ Δ then if h : (Δ.filter (· < q)).Nonempty then
          (Δ.filter (· < q)).max' h else i else q) = j
        simp only [hq.1, ↓reduceIte, hp, ↓reduceDIte]
        exact (Finset.max'_eq_iff _ _ _).2 ⟨Finset.mem_filter.2 ⟨hj, hq.2⟩, fun y hy ↦
          le_of_not_gt fun hlt ↦ not_lt_of_ge (Finset.min'_le (Δ.filter (j < ·)) y
            (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy).1, hlt⟩)) (Finset.mem_filter.1 hy).2⟩
      · have hno : ¬ (Δ.filter (· < Δ.min' hΔ)).Nonempty := fun ⟨x, hx⟩ ↦
          not_le_of_gt (Finset.mem_filter.1 hx).2 (Finset.min'_le Δ x (Finset.mem_filter.1 hx).1)
        simp only [hsucc, ↓reduceDIte, Finset.min'_mem Δ hΔ, ↓reduceIte, hno]
        exact le_antisymm (le_of_not_gt fun hlt ↦
          hsucc ⟨i, Finset.mem_filter.2 ⟨hiΔ, hlt⟩⟩) (hmax ▸ Finset.le_max' Δ j hj)
    · simp [hj]

section DeltaCycleLemmas
variable {i : Fin n} {Δ : Finset (Fin n)} {hΔ : Δ.Nonempty} {hmax : Δ.max' hΔ = i}
/-- `deltaCycle` fixes every element outside $\Delta$. -/
theorem deltaCycle_apply_of_notMem {m : Fin n} (hm : m ∉ Δ) : deltaCycle i Δ hΔ hmax m = m := by
  simp [deltaCycle, hm]
/-- `deltaCycle` sends $\min(\Delta)$ to $i$. -/
@[simp, grind =] theorem deltaCycle_apply_min : deltaCycle i Δ hΔ hmax (Δ.min' hΔ) = i := by
  have hno : ¬ (Δ.filter (· < Δ.min' hΔ)).Nonempty := fun ⟨x, hx⟩ ↦
    not_le_of_gt (Finset.mem_filter.1 hx).2 (Finset.min'_le Δ x (Finset.mem_filter.1 hx).1)
  simp only [deltaCycle, Equiv.coe_fn_mk, Finset.min'_mem Δ hΔ, ↓reduceIte, hno, ↓reduceDIte]
/-- On $j \in \Delta \setminus \{\min(\Delta)\}$, `deltaCycle` gives the predecessor in $\Delta$. -/
theorem deltaCycle_apply_next {j : Fin n} (hj : j ∈ Δ) (hne : j ≠ Δ.min' hΔ) :
    deltaCycle i Δ hΔ hmax j = (Δ.filter (· < j)).max' ⟨Δ.min' hΔ, Finset.mem_filter.2
      ⟨Finset.min'_mem Δ hΔ, lt_of_le_of_ne (Finset.min'_le Δ j hj) hne.symm⟩⟩ := by
  have hprev : (Δ.filter (· < j)).Nonempty := ⟨Δ.min' hΔ, Finset.mem_filter.2
    ⟨Finset.min'_mem Δ hΔ, lt_of_le_of_ne (Finset.min'_le Δ j hj) hne.symm⟩⟩
  simp only [deltaCycle, Equiv.coe_fn_mk, hj, ↓reduceIte, hprev, ↓reduceDIte]
/-- On $j \in \Delta \setminus \{\min(\Delta)\}$, `deltaCycle` strictly decreases $j$. -/
theorem deltaCycle_apply_lt_of_ne_min {j : Fin n} (hj : j ∈ Δ) (hne : j ≠ Δ.min' hΔ) :
    deltaCycle i Δ hΔ hmax j < j := by
  rw [deltaCycle_apply_next hj hne]
  exact (Finset.mem_filter.1 (Finset.max'_mem (Δ.filter (· < j)) _)).2
/-- `deltaCycle` preserves membership in $\Delta$. -/
@[simp, grind =] theorem deltaCycle_apply_mem_iff (j : Fin n) :
    deltaCycle i Δ hΔ hmax j ∈ Δ ↔ j ∈ Δ := by
  by_cases hj : j ∈ Δ
  · simp only [hj, iff_true]; by_cases hne : j = Δ.min' hΔ
    · exact hne ▸ deltaCycle_apply_min.symm ▸ (hmax ▸ Finset.max'_mem Δ hΔ)
    · rw [deltaCycle_apply_next hj hne]
      exact (Finset.mem_filter.1 (Finset.max'_mem (Δ.filter (· < j)) _)).1
  · rw [deltaCycle_apply_of_notMem hj]
/-- `deltaCycle` is strictly increasing on $\Delta \setminus \{\min(\Delta)\}$. -/
theorem deltaCycle_strictMono_of_ne_min {a b : Fin n} (ha : a ∈ Δ) (hb : b ∈ Δ)
    (hane : a ≠ Δ.min' hΔ) (hbne : b ≠ Δ.min' hΔ) (hab : a < b) :
    deltaCycle i Δ hΔ hmax a < deltaCycle i Δ hΔ hmax b :=
  lt_of_lt_of_le (deltaCycle_apply_lt_of_ne_min ha hane) (deltaCycle_apply_next hb hbne ▸
    Finset.le_max' (Δ.filter (· < b)) a (Finset.mem_filter.2 ⟨ha, hab⟩))
/-- On $j \in \Delta \setminus \{i\}$, `(deltaCycle)⁻¹` strictly increases $j$. -/
theorem deltaCycle_symm_apply_gt_of_ne_max {j : Fin n} (hj : j ∈ Δ) (hne : j ≠ i) :
    j < (deltaCycle i Δ hΔ hmax)⁻¹ j := by
  have hs : (Δ.filter (j < ·)).Nonempty := ⟨i, Finset.mem_filter.2
    ⟨hmax ▸ Finset.max'_mem Δ hΔ, lt_of_le_of_ne (hmax ▸ Finset.le_max' Δ j hj) hne⟩⟩
  change j < if j ∈ Δ then if h : (Δ.filter (j < ·)).Nonempty then
    (Δ.filter (j < ·)).min' h else Δ.min' hΔ else j
  simp only [hj, ↓reduceIte, hs, ↓reduceDIte]
  exact (Finset.mem_filter.1 (Finset.min'_mem (Δ.filter (j < ·)) hs)).2
private lemma deltaCycle_symm_apply_mem_iff (j : Fin n) :
    (deltaCycle i Δ hΔ hmax)⁻¹ j ∈ Δ ↔ j ∈ Δ := by
  conv_rhs => rw [← (deltaCycle i Δ hΔ hmax).apply_symm_apply j]
  exact (deltaCycle_apply_mem_iff _).symm
/-- Recovery of $\Delta$ from $\tau_\Delta$: $j \in \Delta \iff j = i \vee \tau_\Delta(j) \ne j$. -/
theorem mem_delta_iff_eq_or_deltaCycle_ne (j : Fin n) :
    j ∈ Δ ↔ j = i ∨ deltaCycle i Δ hΔ hmax j ≠ j :=
  ⟨fun hj ↦ if hji : j = i then Or.inl hji else Or.inr (if hmin : j = Δ.min' hΔ then
      hmin ▸ deltaCycle_apply_min.symm ▸ Ne.symm (hmin ▸ hji)
    else (deltaCycle_apply_lt_of_ne_min hj hmin).ne),
   fun h ↦ h.elim (fun h ↦ h ▸ hmax ▸ Finset.max'_mem Δ hΔ)
    (fun hne ↦ by_contra fun hnot ↦ hne (deltaCycle_apply_of_notMem hnot))⟩
end DeltaCycleLemmas

/-- When $\Delta = \{i\}$, $\tau_{\{i\}} = 1$. -/
@[simp, grind =] theorem deltaCycle_singleton (i : Fin n) :
    deltaCycle i {i} (Finset.singleton_nonempty i) (Finset.max'_singleton i) = 1 :=
  Equiv.ext fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa [Finset.min'_singleton] using deltaCycle_apply_min (i := j) (Δ := {j})
        (hΔ := Finset.singleton_nonempty j) (hmax := Finset.max'_singleton j)
    · exact deltaCycle_apply_of_notMem (by simp [hj])
/-- The subset $\Delta$ (with $\max(\Delta) = i$) is uniquely determined by $\tau_\Delta$. -/
theorem deltaCycle_injective_on_set {i : Fin n} {Δ₁ Δ₂ : Finset (Fin n)}
    {h₁ : Δ₁.Nonempty} {h₂ : Δ₂.Nonempty} {hm₁ : Δ₁.max' h₁ = i} {hm₂ : Δ₂.max' h₂ = i}
    (heq : deltaCycle i Δ₁ h₁ hm₁ = deltaCycle i Δ₂ h₂ hm₂) : Δ₁ = Δ₂ := by
  ext j; rw [mem_delta_iff_eq_or_deltaCycle_ne (hmax := hm₁),
    mem_delta_iff_eq_or_deltaCycle_ne (hmax := hm₂), heq]
end DeltaCycle

/-! ### Explicit construction of `stdFlagOfDecoratedPerm` -/

section ConstructStandardFlag
variable (K : Type*) [Field K] {n : ℕ}

section HatMap
variable (i : Fin n) (Δ : Finset (Fin n)) (hΔ : Δ.Nonempty) (hmax : Δ.max' hΔ = i)
/-- The element $b_\Delta^i \in B^i \le \mathrm{GL}_n(K)$ sending $e_j \mapsto \hat{e}_j$ for
$j \in \Delta \setminus \{i\}$ and fixing $e_m$ otherwise. -/
noncomputable def hatMapGL : GL (Fin n) K :=
  let M : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun r c ↦ if r = c then 1 else if r = i ∧ c ∈ Δ.erase i then 1 else 0
  have hup : Mᵀ.IsUpperTriangular := fun r c hcr ↦ by
    have hcr' : c ≠ r := hcr.ne
    simp only [M, Matrix.transpose_apply, Matrix.of_apply, hcr', ↓reduceIte]
    split_ifs with h
    · exact (not_lt_of_ge (h.1 ▸ hmax ▸ Finset.le_max' Δ r (Finset.mem_of_mem_erase h.2)) hcr).elim
    · rfl
  Matrix.GeneralLinearGroup.mkOfDetNeZero M
    (by rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hup]; simp [M])
/-- Matrix entries of `hatMapGL`. -/
@[simp, grind =] theorem hatMapGL_apply (r c : Fin n) :
    ((hatMapGL K i Δ hΔ hmax : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) r c =
      if r = c then 1 else if r = i ∧ c ∈ Δ.erase i then 1 else 0 := by rfl
/-- Action of `hatMapGL` on $e_j$: produces $\hat{e}_j$ for $j \in \Delta \setminus \{i\}$ and
fixes $e_j$ otherwise. -/
theorem hatMapGL_mulVec_single (j : Fin n) :
    ((hatMapGL K i Δ hΔ hmax : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
        (Pi.single j (1 : K) : Fin n → K) = stdOrHatVec K i j (decide (j ∈ Δ.erase i)) := by
  ext r; rw [Matrix.mulVec_single_one, Matrix.col_apply, hatMapGL_apply]
  by_cases hj : j ∈ Δ.erase i
  · simp only [hj, decide_true, stdOrHatVec_true, hatVec_apply]
    by_cases hrj : r = j
    · subst hrj; simp [Finset.ne_of_mem_erase hj]
    · by_cases hri : r = i
      · subst hri; simp [hrj]
      · simp [hrj, hri]
  · simp [hj, Pi.single_apply]
/-- `hatMapGL` lies in the shifted Borel subgroup $B^i$. -/
theorem hatMapGL_mem_shiftedBorel : hatMapGL K i Δ hΔ hmax ∈ shiftedBorel K i := by
  rw [mem_shiftedBorel_iff]; intro r c hcr
  have hrc : r ≠ c := fun h ↦ lt_irrefl _ (h ▸ hcr)
  have hri : r ≠ i := fun h ↦ by
    subst h; have h0 : ((iCycle r)⁻¹ r).val = 0 := by rw [iCycle_symm_apply_self]
    have hlt : ((iCycle r)⁻¹ c).val < ((iCycle r)⁻¹ r).val := hcr; omega
  simp [hatMapGL_apply, hrc, hri]
end HatMap

/-- The matrix $b_\Delta^i \cdot P_{\tau_\Delta w} \in \mathrm{GL}_n(K)$ whose columns are the
vectors of $\mathcal{F}_{(w,\Delta)}$. -/
noncomputable def stdFormGL (i : Fin n) (p : DecoratedPermAt n i) : GL (Fin n) K :=
  hatMapGL K i p.1.subset p.1.nonempty p.2 *
    TauCeti.permutationGL (k := K) (deltaCycle i p.1.subset p.1.nonempty p.2 * p.1.perm)
/-- Column $k$ of `stdFormGL K i p` is `stdOrHatVec` at index $\tau_\Delta(w(k))$. -/
theorem stdFormGL_col (i : Fin n) (p : DecoratedPermAt n i) (k : Fin n) :
    ((stdFormGL K i p : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).col k =
      stdOrHatVec K i (deltaCycle i p.1.subset p.1.nonempty p.2 (p.1.perm k))
        (decide (deltaCycle i p.1.subset p.1.nonempty p.2 (p.1.perm k) ∈ p.1.subset.erase i)) := by
  let τ := deltaCycle i p.1.subset p.1.nonempty p.2; rw [← Matrix.mulVec_single_one]
  change (((hatMapGL K i p.1.subset p.1.nonempty p.2 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
      ((TauCeti.permutationGL (k := K) (τ * p.1.perm) : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K)) *ᵥ (Pi.single k (1 : K) : Fin n → K) = _
  rw [← Matrix.mulVec_mulVec, permutationGL_mulVec,
    show (Pi.single k (1 : K) : Fin n → K) ∘ (τ * p.1.perm).symm =
      Pi.single (τ (p.1.perm k)) (1 : K) by
      ext r; simp only [Function.comp_apply, Pi.single_apply, Equiv.symm_apply_eq]; rfl]
  exact hatMapGL_mulVec_single K i p.1.subset p.1.nonempty p.2 (τ (p.1.perm k))
/-- Remark `\label{r:combinatorial}` and Equation `\label{eq:secondflag}`: the flag
$\mathcal{F}_{(w,\Delta)}$ from $\tau_\Delta w(\mathcal{E})$ with hats on $\Delta \setminus \{i\}$.
-/
noncomputable def stdFlagOfDecoratedPerm (i : Fin n) (p : DecoratedPermAt n i) :
    CompleteFlag K n (Fin n → K) := flagOfMatrix K (stdFormGL K i p)
/-- Factorization $\mathcal{F}_{(w,\Delta)} = b_\Delta^i \cdot (\tau_\Delta w \cdot \mathcal{E})$.
-/
theorem stdFlagOfDecoratedPerm_eq_hatMapGL_smul (i : Fin n) (p : DecoratedPermAt n i) :
    stdFlagOfDecoratedPerm K i p = hatMapGL K i p.1.subset p.1.nonempty p.2 •
      (TauCeti.permutationGL (k := K) (deltaCycle i p.1.subset p.1.nonempty p.2 * p.1.perm) •
        stdCompleteFlag K n) := by rw [stdFlagOfDecoratedPerm, flagOfMatrix, stdFormGL, mul_smul]
/-- Explicit span formula for each subspace of `stdFlagOfDecoratedPerm K i p`. -/
theorem stdFlagOfDecoratedPerm_subspace (i : Fin n) (p : DecoratedPermAt n i) (m : Fin (n + 1)) :
    (stdFlagOfDecoratedPerm K i p).subspace m = Submodule.span K
      ((fun k : Fin n ↦ stdOrHatVec K i (deltaCycle i p.1.subset p.1.nonempty p.2 (p.1.perm k))
          (decide (deltaCycle i p.1.subset p.1.nonempty p.2 (p.1.perm k) ∈ p.1.subset.erase i))) ''
        {k : Fin n | k.val < m.val}) := by
  rw [stdFlagOfDecoratedPerm, flagOfMatrix_subspace]; simp_rw [stdFormGL_col]
/-- Every flag `stdFlagOfDecoratedPerm K i p` is in $i$-standard form. -/
theorem isIStandardForm_stdFlagOfDecoratedPerm (i : Fin n) (p : DecoratedPermAt n i) :
    IsIStandardForm K i (stdFlagOfDecoratedPerm K i p) := by
  let Δ := p.1.subset; let hΔ := p.1.nonempty; let w := p.1.perm
  let τ := deltaCycle i Δ hΔ p.2
  have hhat_mem (k : Fin n) (hm : τ (w k) ∈ Δ.erase i) : w k ∈ Δ ∧ w k ≠ Δ.min' hΔ :=
    ⟨(deltaCycle_apply_mem_iff (hmax := p.2) _).1 (Finset.mem_of_mem_erase hm),
      fun h ↦ Finset.ne_of_mem_erase hm (h ▸ deltaCycle_apply_min)⟩
  refine ⟨fun k ↦ τ (w k), fun k ↦ decide (τ (w k) ∈ Δ.erase i), ?_,
    ⟨w⁻¹ (Δ.min' hΔ), by simp [τ, w], by simp [τ, w]⟩, ?_, ?_,
    stdFlagOfDecoratedPerm_subspace K i p⟩
  · intro k hk; have hm := of_decide_eq_true hk
    exact lt_of_le_of_ne (p.2 ▸ Finset.le_max' Δ _ (Finset.mem_of_mem_erase hm))
      (Finset.ne_of_mem_erase hm)
  · intro k ℓ hki _ hkl
    have hwk : w k = Δ.min' hΔ := τ.injective (hki.trans deltaCycle_apply_min.symm)
    rw [decide_eq_false_iff_not]; intro hm; obtain ⟨hwlΔ, hwl_ne⟩ := hhat_mem ℓ hm
    have hlt : w k < w ℓ := hwk ▸ lt_of_le_of_ne (Finset.min'_le Δ (w ℓ) hwlΔ) hwl_ne.symm
    exact lt_asymm hkl (by simpa [w] using p.1.strictAntiOn (hwk ▸ Finset.min'_mem Δ hΔ) hwlΔ hlt)
  · intro ℓ k hlk hℓ hk
    obtain ⟨hwℓΔ, hwℓ_ne⟩ := hhat_mem ℓ (of_decide_eq_true hℓ)
    obtain ⟨hwkΔ, hwk_ne⟩ := hhat_mem k (of_decide_eq_true hk)
    exact deltaCycle_strictMono_of_ne_min hwkΔ hwℓΔ hwk_ne hwℓ_ne <|
      lt_of_not_ge fun hge ↦ hge.eq_or_lt.elim (fun h ↦ hlk.ne (w.injective h))
        fun h ↦ lt_asymm hlk (by simpa [w] using p.1.strictAntiOn hwℓΔ hwkΔ h)
/-- The flag `stdFlagOfDecoratedPerm K i p` lies in the $B^i$-orbit of
$\tau_\Delta w \cdot \mathcal{E}$ (Proposition `\label{p:iandtildeflags}`). -/
theorem exists_shiftedBorel_smul_cyclePermFlag_eq_stdFlag (i : Fin n) (p : DecoratedPermAt n i) :
    ∃ b ∈ shiftedBorel K i, b • (TauCeti.permutationGL (k := K)
      (deltaCycle i p.1.subset p.1.nonempty p.2 * p.1.perm) • stdCompleteFlag K n) =
      stdFlagOfDecoratedPerm K i p :=
  ⟨hatMapGL K i p.1.subset p.1.nonempty p.2,
    hatMapGL_mem_shiftedBorel K i p.1.subset p.1.nonempty p.2,
    (stdFlagOfDecoratedPerm_eq_hatMapGL_smul K i p).symm⟩
end ConstructStandardFlag

/-! ### Geometric proof of Theorem `\label{thm:istd}` -/

section TheoremIStdProof
variable (K : Type*) [Field K] {n : ℕ}

section StabTransport
variable (i : Fin n) (Δ : Finset (Fin n)) (hΔ : Δ.Nonempty) (hmax : Δ.max' hΔ = i)

private noncomputable def stabTransportGL : borelLineStab K i :=
  let M : Matrix (Fin n) (Fin n) K := Matrix.of fun r c ↦
    if r = c then (if r ∈ Δ.erase i then -1 else 1)
    else if c ∈ Δ.erase i ∧ c ≠ Δ.min' hΔ ∧ r = deltaCycle i Δ hΔ hmax c then 1 else 0
  have hup : M.IsUpperTriangular := fun r c hcr ↦ by
    have hrc : r ≠ c := hcr.ne'; simp only [M, Matrix.of_apply, hrc, ↓reduceIte]
    split_ifs with h
    · exact (lt_asymm hcr (h.2.2 ▸ deltaCycle_apply_lt_of_ne_min
        (Finset.mem_of_mem_erase h.1) h.2.1)).elim
    · rfl
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hup]
    exact Finset.prod_ne_zero_iff.2 fun r _ ↦ by
      simp only [M, Matrix.of_apply, ↓reduceIte]; split_ifs <;> simp
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, (mem_borelLineStab_iff K i).2
    ⟨TauCeti.UpperTriangularGroup.mem_iff.2 hup, fun r hr ↦ by simp [M, hr.ne]⟩⟩

private lemma stabTransportGL_mulVec_single (c : Fin n) :
    ((stabTransportGL K i Δ hΔ hmax : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
        (Pi.single c (1 : K) : Fin n → K) =
      if c ∈ Δ.erase i then -(Pi.single c (1 : K) : Fin n → K) +
        if c ≠ Δ.min' hΔ then Pi.single (deltaCycle i Δ hΔ hmax c) (1 : K) else 0
      else Pi.single c (1 : K) := by
  ext r; rw [Matrix.mulVec_single_one, Matrix.col_apply]
  change (if r = c then (if r ∈ Δ.erase i then (-1 : K) else 1)
    else if c ∈ Δ.erase i ∧ c ≠ Δ.min' hΔ ∧ r = deltaCycle i Δ hΔ hmax c then 1 else 0) = _
  by_cases hrc : r = c
  · subst hrc; by_cases hc : r ∈ Δ.erase i
    · simp only [hc, ↓reduceIte, Pi.add_apply, Pi.neg_apply, Pi.single_eq_same]
      by_cases hmin : r = Δ.min' hΔ
      · simp only [ne_eq, hmin, not_true_eq_false, ↓reduceIte, Pi.zero_apply, add_zero]
      · have hne : deltaCycle i Δ hΔ hmax r ≠ r :=
          (deltaCycle_apply_lt_of_ne_min (Finset.mem_of_mem_erase hc) hmin).ne
        simp only [ne_eq, hmin, not_false_eq_true, ↓reduceIte,
          Pi.single_eq_of_ne hne.symm, add_zero]
    · simp only [hc, ↓reduceIte, Pi.single_eq_same]
  · simp only [hrc, ↓reduceIte]; by_cases hc : c ∈ Δ.erase i
    · simp only [hc, true_and, ↓reduceIte, Pi.add_apply, Pi.neg_apply, Pi.single_eq_of_ne hrc,
        neg_zero, zero_add]
      by_cases hmin : c = Δ.min' hΔ
      · simp only [ne_eq, hmin, not_true_eq_false, false_and, ↓reduceIte, Pi.zero_apply]
      · simp only [ne_eq, hmin, not_false_eq_true, true_and, ↓reduceIte, Pi.single_apply]
    · simp only [hc, false_and, ↓reduceIte, Pi.single_eq_of_ne hrc]

private lemma stabTransport_lineToStdBasis_single_self :
    ((stabTransportGL K i Δ hΔ hmax : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
      (((lineToStdBasisGL K i Δ hΔ hmax : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
        (Pi.single i (1 : K) : Fin n → K)) =
      if i = Δ.min' hΔ then Pi.single i (1 : K)
      else hatVec K i (deltaCycle i Δ hΔ hmax i) := by
  let S := ((stabTransportGL K i Δ hΔ hmax : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  let τ := deltaCycle i Δ hΔ hmax
  rw [lineToStdBasisGL_mulVec_single_self, Matrix.mulVec_sub, Matrix.mulVec_sum,
    show S *ᵥ (Pi.single i (1 : K) : Fin n → K) = Pi.single i (1 : K) by
      simpa [S] using stabTransportGL_mulVec_single K i Δ hΔ hmax i]
  by_cases himin : i = Δ.min' hΔ
  · have hempty : Δ.erase i = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun j hj ↦
      Finset.ne_of_mem_erase hj (le_antisymm (hmax ▸ Finset.le_max' Δ j
        (Finset.mem_of_mem_erase hj)) (himin ▸ Finset.min'_le Δ j (Finset.mem_of_mem_erase hj)))
    rw [hempty, Finset.sum_empty, sub_zero]; simp only [himin, ↓reduceIte]
  · simp only [himin, ↓reduceIte]
    have hhi : i ∈ Δ := hmax ▸ Finset.max'_mem Δ hΔ
    have hτi_mem : τ i ∈ Δ.erase i := Finset.mem_erase.2
      ⟨(deltaCycle_apply_lt_of_ne_min hhi himin).ne,
        (deltaCycle_apply_mem_iff (hmax := hmax) i).2 hhi⟩
    have hbij : ∑ j ∈ (Δ.erase i).filter (· ≠ Δ.min' hΔ), (Pi.single (τ j) (1 : K) : Fin n → K) =
        ∑ y ∈ (Δ.erase i).erase (τ i), (Pi.single y (1 : K) : Fin n → K) :=
      Finset.sum_nbij' (⇑τ) (⇑τ⁻¹) (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_erase] at hj ⊢
          exact ⟨fun h ↦ hj.1.1 (τ.injective h),
            fun h ↦ hj.2 (τ.injective (h.trans deltaCycle_apply_min.symm)),
            (deltaCycle_apply_mem_iff (hmax := hmax) j).2 hj.1.2⟩)
        (fun y hy ↦ by
          simp only [Finset.mem_erase, Finset.mem_filter] at hy ⊢
          have hτy := (Equiv.apply_symm_apply τ y).symm
          exact ⟨⟨fun h ↦ hy.1 (by rwa [← Equiv.Perm.inv_def, h] at hτy),
            (deltaCycle_symm_apply_mem_iff (hmax := hmax) y).2 hy.2.2⟩,
            fun h ↦ hy.2.1 (by rw [hτy, ← Equiv.Perm.inv_def, h, deltaCycle_apply_min])⟩)
        (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)
    have hterm (j : Fin n) (hj : j ∈ Δ.erase i) : S *ᵥ (Pi.single j (1 : K) : Fin n → K) =
        -(Pi.single j (1 : K) : Fin n → K) +
          if j ≠ Δ.min' hΔ then Pi.single (τ j) (1 : K) else 0 := by
      change ((stabTransportGL K i Δ hΔ hmax : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ _ = _
      rw [stabTransportGL_mulVec_single]; simp only [hj, ↓reduceIte, τ]
    have hsum : ∑ j ∈ Δ.erase i, S *ᵥ (Pi.single j (1 : K) : Fin n → K) =
        -(Pi.single (τ i) (1 : K) : Fin n → K) := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.sum_filter, hbij, ← Finset.add_sum_erase _ _ hτi_mem]; abel
    rw [hsum, sub_neg_eq_add, hatVec]; abel
end StabTransport

/-- Explicit $S_i$-action identity from the proof of Theorem `\label{thm:istd}` (`Sinew.tex`
lines 787–812): `stdFlagOfDecoratedPerm K i p` lies in the $S_i$-orbit of
$b \cdot (w \cdot \mathcal{E})$. -/
theorem exists_stab_smul_eq_stdFlagOfDecoratedPerm (i : Fin n) (p : DecoratedPermAt n i) :
    ∃ s : borelLineStab K i, (s : GL (Fin n) K) •
      ((lineToStdBasisGL K i p.1.subset p.1.nonempty p.2 : GL (Fin n) K) •
        (TauCeti.permutationGL (k := K) p.1.perm • stdCompleteFlag K n)) =
      stdFlagOfDecoratedPerm K i p := by
  let Δ := p.1.subset; let hΔ := p.1.nonempty; let w := p.1.perm
  let τ := deltaCycle i Δ hΔ p.2; let b := lineToStdBasisGL K i Δ hΔ p.2
  let S := stabTransportGL K i Δ hΔ p.2
  let Umat : Matrix (Fin n) (Fin n) K := Matrix.of fun r c ↦
    if r = c then 1 else if w c ∈ Δ.erase i ∧ r = w⁻¹ (τ⁻¹ (w c)) then -1 else 0
  have hU_up : Umat.IsUpperTriangular := fun r c hcr ↦ by
    have hrc : r ≠ c := hcr.ne'; simp only [Umat, Matrix.of_apply, hrc, ↓reduceIte]
    split_ifs with h
    · have hwcΔ := Finset.mem_of_mem_erase h.1
      have hrc' : r < c := by
        simpa [w, h.2] using p.1.strictAntiOn hwcΔ
          ((deltaCycle_symm_apply_mem_iff (hmax := p.2) _).2 hwcΔ)
          (deltaCycle_symm_apply_gt_of_ne_max (hΔ := hΔ) (hmax := p.2) hwcΔ
            (Finset.ne_of_mem_erase h.1))
      exact (lt_asymm hcr hrc').elim
    · rfl
  let U : GL (Fin n) K := Matrix.GeneralLinearGroup.mkOfDetNeZero Umat
    (by rw [Matrix.det_of_isUpperTriangular hU_up]; simp [Umat])
  have hcol (c : Fin n) : ((((S : GL (Fin n) K) * (b : GL (Fin n) K)) *
        TauCeti.permutationGL (k := K) w : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
          (Pi.single c (1 : K) : Fin n → K) =
      ((stdFormGL K i p * U : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
        (Pi.single c (1 : K) : Fin n → K) := by
    have hperm_s : ((TauCeti.permutationGL (k := K) w : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
        (Pi.single c (1 : K) : Fin n → K) = Pi.single (w c) (1 : K) := by
      rw [permutationGL_mulVec]; ext j; simp [Pi.single_apply, Equiv.symm_apply_eq]
    have hU_s : (U : Matrix (Fin n) (Fin n) K) *ᵥ (Pi.single c (1 : K) : Fin n → K) =
        if w c ∈ Δ.erase i then Pi.single c (1 : K) - Pi.single (w⁻¹ (τ⁻¹ (w c))) (1 : K)
        else Pi.single c (1 : K) := by
      ext j; rw [Matrix.mulVec_single_one, Matrix.col_apply]; change Umat j c = _
      by_cases hwc : w c ∈ Δ.erase i
      · have hne : w⁻¹ (τ⁻¹ (w c)) ≠ c := fun h ↦
          (deltaCycle_symm_apply_gt_of_ne_max (hΔ := hΔ) (hmax := p.2)
            (Finset.mem_of_mem_erase hwc) (Finset.ne_of_mem_erase hwc)).ne'
            (by simpa [w] using congrArg (⇑w) h)
        by_cases hjc : j = c
        · subst hjc; simp only [Umat, Matrix.of_apply, hwc, ↓reduceIte, Pi.sub_apply,
            Pi.single_eq_same, Pi.single_eq_of_ne hne.symm, sub_zero]
        · simp only [Umat, Matrix.of_apply, hjc, hwc, true_and, ↓reduceIte, Pi.sub_apply,
            Pi.single_eq_of_ne hjc, Pi.single_apply, zero_sub]; split_ifs <;> simp
      · simp only [Umat, Matrix.of_apply, hwc, false_and, ↓reduceIte, Pi.single_apply]
    have hstd_s (m : Fin n) : ((stdFormGL K i p : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
        (Pi.single m (1 : K) : Fin n → K) =
        stdOrHatVec K i (τ (w m)) (decide (τ (w m) ∈ Δ.erase i)) := by
      rw [Matrix.mulVec_single_one]; exact stdFormGL_col K i p m
    simp only [Units.val_mul, ← Matrix.mulVec_mulVec, hperm_s, hU_s]
    by_cases hwc : w c ∈ Δ.erase i
    · simp only [hwc, ↓reduceIte, Matrix.mulVec_sub, hstd_s]
      rw [show τ (w (w⁻¹ (τ⁻¹ (w c)))) = w c by simp [w, τ], decide_eq_true hwc, stdOrHatVec_true,
        lineToStdBasisGL_mulVec_single_ne K i Δ hΔ p.2 (Finset.ne_of_mem_erase hwc),
        stabTransportGL_mulVec_single]
      simp only [hwc, ↓reduceIte]; by_cases hmin : w c = Δ.min' hΔ
      · rw [show τ (w c) = i from hmin ▸ deltaCycle_apply_min,
          decide_eq_false (Finset.notMem_erase i Δ), stdOrHatVec_false, hatVec]
        simp only [ne_eq, hmin, not_true_eq_false, ↓reduceIte, add_zero]; abel
      · have hτmem : τ (w c) ∈ Δ.erase i := Finset.mem_erase.2
          ⟨fun h ↦ hmin (τ.injective (h.trans deltaCycle_apply_min.symm)),
            (deltaCycle_apply_mem_iff (hmax := p.2) _).2 (Finset.mem_of_mem_erase hwc)⟩
        simp only [ne_eq, hmin, not_false_eq_true, ↓reduceIte, decide_eq_true hτmem,
          stdOrHatVec_true, hatVec]; abel
    · simp only [hwc, ↓reduceIte, hstd_s]; by_cases hwci : w c = i
      · rw [hwci, stabTransport_lineToStdBasis_single_self]; by_cases himin : i = Δ.min' hΔ
        · rw [show τ i = i by conv_lhs => rw [himin]; exact deltaCycle_apply_min,
            decide_eq_false (Finset.notMem_erase i Δ), stdOrHatVec_false]
          simp only [himin, ↓reduceIte]
        · have hhi : i ∈ Δ := p.2 ▸ Finset.max'_mem Δ hΔ
          have hτi_mem : τ i ∈ Δ.erase i := Finset.mem_erase.2
            ⟨(deltaCycle_apply_lt_of_ne_min hhi himin).ne,
              (deltaCycle_apply_mem_iff (hmax := p.2) i).2 hhi⟩
          simp only [himin, ↓reduceIte, decide_eq_true hτi_mem, stdOrHatVec_true, τ]
      · rw [lineToStdBasisGL_mulVec_single_ne K i Δ hΔ p.2 hwci, stabTransportGL_mulVec_single,
          deltaCycle_apply_of_notMem (fun h ↦ hwc (Finset.mem_erase.2 ⟨hwci, h⟩)),
          decide_eq_false hwc, stdOrHatVec_false]; simp only [hwc, ↓reduceIte]
  have hfac : ((S : GL (Fin n) K) * (b : GL (Fin n) K)) * TauCeti.permutationGL (k := K) w =
      stdFormGL K i p * U := by
    apply Units.ext; ext r c; have h := hcol c
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h; exact congrFun h r
  have hUfix : U • stdCompleteFlag K n = stdCompleteFlag K n :=
    MulAction.mem_stabilizer_iff.1 ((stabilizer_stdCompleteFlag K n).symm ▸
      TauCeti.UpperTriangularGroup.mem_iff.2 hU_up)
  refine ⟨S, ?_⟩
  change (S : GL (Fin n) K) • ((b : GL (Fin n) K) •
    (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n)) = stdFlagOfDecoratedPerm K i p
  rw [← mul_smul, ← mul_smul, hfac, mul_smul, hUfix, stdFlagOfDecoratedPerm, flagOfMatrix]

/-- Compatibility of `stdFlagOfDecoratedPerm` with Magyar's $S_i$-orbit map: $Q_{(w,\Delta)} =
S_i \cdot \mathcal{F}_{(w,\Delta)}$. -/
theorem stdFlagOfDecoratedPerm_mem_magyarStabOrb (i : Fin n) (p : DecoratedPermAt n i) :
    magyarStabOrbQuot K i p = Quotient.mk'' (stdFlagOfDecoratedPerm K i p) := by
  obtain ⟨s, hs⟩ := exists_stab_smul_eq_stdFlagOfDecoratedPerm K i p
  rw [magyarStabOrbQuot_apply]
  exact (Quotient.sound' (⟨s, hs⟩ : MulAction.orbitRel (borelLineStab K i) _ _ _)).symm
/-- From the proof of Theorem `\label{thm:istd}` (`Sinew.tex` lines 823–840):
$\mathcal{F}_{(w,\Delta)}$ lies in the $B$-orbit of $w \cdot \mathcal{E}$. -/
theorem exists_borel_smul_permFlag_eq_stdFlag (i : Fin n) (p : DecoratedPermAt n i) :
    ∃ b ∈ TauCeti.upperTriangularGroup (Fin n) K,
      b • (TauCeti.permutationGL (k := K) p.1.perm • stdCompleteFlag K n) =
        stdFlagOfDecoratedPerm K i p := by
  obtain ⟨s, hs⟩ := exists_stab_smul_eq_stdFlagOfDecoratedPerm K i p
  let b₀ := lineToStdBasisGL K i p.1.subset p.1.nonempty p.2
  exact ⟨(s : GL (Fin n) K) * (b₀ : GL (Fin n) K),
    mul_mem ((mem_borelLineStab_iff K i).1 s.2).1 b₀.2, by rw [mul_smul]; exact hs⟩
/-- Injectivity of `stdFlagOfDecoratedPerm K i` via Magyar's parametrization. -/
theorem stdFlagOfDecoratedPerm_injective (i : Fin n) :
    Function.Injective (stdFlagOfDecoratedPerm K i) := fun p₁ p₂ h ↦
  (magyarStabOrbQuot K i).injective (by
    rw [stdFlagOfDecoratedPerm_mem_magyarStabOrb, stdFlagOfDecoratedPerm_mem_magyarStabOrb, h])

private abbrev IsIStdPair (i : Fin n) (F : CompleteFlag K n (Fin n → K))
    (idx : Fin n → Fin n) (isHat : Fin n → Bool) : Prop :=
  (∀ k, isHat k = true → idx k < i) ∧ (∃ k, idx k = i ∧ isHat k = false) ∧
  (∀ k ℓ, idx k = i → isHat k = false → k < ℓ → isHat ℓ = false) ∧
  (∀ ℓ k, ℓ < k → isHat ℓ = true → isHat k = true → idx k < idx ℓ) ∧
  (∀ m : Fin (n + 1), F.subspace m = Submodule.span K
    ((fun k : Fin n ↦ stdOrHatVec K i (idx k) (isHat k)) '' {k : Fin n | k.val < m.val}))

private lemma decide_mem_erase_delta_eq {i : Fin n} {idx : Fin n → Fin n} {isHat : Fin n → Bool}
    (hhat : ∀ k, isHat k = true → idx k < i) (hbij : Function.Bijective idx) (k : Fin n) :
    decide (idx k ∈ (insert i ((Finset.univ.filter fun r ↦ isHat r = true).image idx)).erase i) =
      isHat k := by
  have hiff : idx k ∈ (insert i ((Finset.univ.filter fun r ↦ isHat r = true).image idx)).erase i ↔
      isHat k = true := ⟨fun h ↦ by
    obtain ⟨k', hk', heq⟩ := Finset.mem_image.1
      ((Finset.mem_insert.1 (Finset.mem_of_mem_erase h)).resolve_left (Finset.ne_of_mem_erase h))
    exact hbij.1 heq ▸ (Finset.mem_filter.1 hk').2, fun hk ↦ Finset.mem_erase.2
    ⟨(hhat k hk).ne, Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩, rfl⟩)⟩⟩
  cases hk : isHat k
  · simp only [decide_eq_false_iff_not, hiff, hk, Bool.false_eq_true, not_false_eq_true]
  · simp only [decide_eq_true_iff, hiff, hk]

private noncomputable def decoratedPermOfPair {i : Fin n} {F : CompleteFlag K n (Fin n → K)}
    {idx : Fin n → Fin n} {isHat : Fin n → Bool}
    (hw : IsIStdPair K i F idx isHat) : DecoratedPermAt n i :=
  have hbij := bijective_idx_of_isIStandardForm K hw.1 hw.2.1 hw.2.2.2.2
  let permIdx : Equiv.Perm (Fin n) := Equiv.ofBijective idx hbij
  let Δ : Finset (Fin n) := insert i ((Finset.univ.filter fun k ↦ isHat k = true).image idx)
  have hΔ : Δ.Nonempty := Finset.insert_nonempty i _
  have hmax : Δ.max' hΔ = i := max'_insert_hat_image hw.1
  let τ := deltaCycle i Δ hΔ hmax
  have hanti : StrictAntiOn (⇑(τ⁻¹ * permIdx)⁻¹) (Δ : Set (Fin n)) := fun a ha b hb hab ↦ by
    have hbne : b ≠ Δ.min' hΔ := fun h ↦ not_le_of_gt hab (h ▸ Finset.min'_le Δ a ha)
    let kb := permIdx⁻¹ (τ b); let ka := permIdx⁻¹ (τ a)
    have hidx_x (x : Fin n) : idx (permIdx⁻¹ x) = x := permIdx.apply_symm_apply x
    have hhat_of (x : Fin n) (hx : x ∈ Δ) (hxne : x ≠ Δ.min' hΔ) :
        isHat (permIdx⁻¹ (τ x)) = true := by
      rw [← decide_mem_erase_delta_eq hw.1 hbij, decide_eq_true_iff, hidx_x]
      exact Finset.mem_erase.2 ⟨(lt_of_lt_of_le (deltaCycle_apply_lt_of_ne_min hx hxne)
        (hmax ▸ Finset.le_max' Δ x hx)).ne, (deltaCycle_apply_mem_iff (hmax := hmax) x).2 hx⟩
    have hkb_hat : isHat kb = true := hhat_of b hb hbne
    change kb < ka; by_cases hamin : a = Δ.min' hΔ
    · have hka_idx : idx ka = i := (hidx_x (τ a)).trans (hamin ▸ deltaCycle_apply_min)
      have hka_hat : isHat ka = false := by
        cases h : isHat ka with | false => rfl | true => exact ((hw.1 ka h).ne hka_idx).elim
      exact lt_of_not_ge fun hge ↦ hge.eq_or_lt.elim
        (fun h ↦ absurd (h ▸ hka_hat) (by simp [hkb_hat]))
        (fun h ↦ absurd ((hw.2.2.1 ka kb hka_idx hka_hat h).symm.trans hkb_hat) Bool.false_ne_true)
    · have hidx_lt : idx ka < idx kb := (hidx_x (τ a)).symm ▸ (hidx_x (τ b)).symm ▸
        deltaCycle_strictMono_of_ne_min ha hb hamin hbne hab
      exact lt_of_not_ge fun hge ↦ hge.eq_or_lt.elim (fun h ↦ lt_irrefl _ (h ▸ hidx_lt))
        fun h ↦ lt_asymm hidx_lt (hw.2.2.2.1 ka kb h (hhat_of a ha hamin) hkb_hat)
  ⟨DecoratedPerm.mk (τ⁻¹ * permIdx) Δ hΔ hanti, hmax⟩

private lemma deltaCycle_decoratedPermOfPair_perm {i : Fin n} {F : CompleteFlag K n (Fin n → K)}
    {idx : Fin n → Fin n} {isHat : Fin n → Bool} (hw : IsIStdPair K i F idx isHat) (k : Fin n) :
    deltaCycle i (decoratedPermOfPair K hw).1.subset (decoratedPermOfPair K hw).1.nonempty
      (decoratedPermOfPair K hw).2 ((decoratedPermOfPair K hw).1.perm k) = idx k := by
  let p := decoratedPermOfPair K hw
  change deltaCycle i p.1.subset p.1.nonempty p.2
    ((deltaCycle i p.1.subset p.1.nonempty p.2)⁻¹ (idx k)) = idx k; simp

private lemma stdFlagOfDecoratedPerm_decoratedPermOfPair {i : Fin n}
    {F : CompleteFlag K n (Fin n → K)} {idx : Fin n → Fin n} {isHat : Fin n → Bool}
    (hw : IsIStdPair K i F idx isHat) :
    stdFlagOfDecoratedPerm K i (decoratedPermOfPair K hw) = F := by
  have hbij := bijective_idx_of_isIStandardForm K hw.1 hw.2.1 hw.2.2.2.2
  ext m v; rw [stdFlagOfDecoratedPerm_subspace, hw.2.2.2.2 m]
  simp_rw [deltaCycle_decoratedPermOfPair_perm K hw,
    show ∀ k : Fin n, decide (idx k ∈ (decoratedPermOfPair K hw).1.subset.erase i) =
      isHat k from fun k ↦ decide_mem_erase_delta_eq hw.1 hbij k]

/-- Remark `\label{r:combinatorial}` inverse: extract $(w_{\mathcal{F}}, \Delta_{\mathcal{F}})
\in \widehat{\Sigma}_n(i)$ from a flag in $i$-standard form. -/
noncomputable def decoratedPermOfStdFlag (i : Fin n) (F : StandardFlag K i) : DecoratedPermAt n i :=
  decoratedPermOfPair K F.spec
/-- The subset component of `decoratedPermOfStdFlag K i F` is `F.delta`. -/
@[simp, grind =] theorem decoratedPermOfStdFlag_subset (i : Fin n) (F : StandardFlag K i) :
    (decoratedPermOfStdFlag K i F).1.subset = F.delta := by rfl
/-- The permutation component of `decoratedPermOfStdFlag K i F` is $\tau_\Delta^{-1} \pi_F$. -/
@[simp, grind =] theorem decoratedPermOfStdFlag_perm (i : Fin n) (F : StandardFlag K i) :
    (decoratedPermOfStdFlag K i F).1.perm =
      (deltaCycle i F.delta F.delta_nonempty F.delta_max')⁻¹ * F.perm := by rfl
/-- Right-inverse identity: `stdFlagOfDecoratedPerm K i (decoratedPermOfStdFlag K i F) = F.1`. -/
theorem stdFlagOfDecoratedPerm_decoratedPermOfStdFlag (i : Fin n) (F : StandardFlag K i) :
    stdFlagOfDecoratedPerm K i (decoratedPermOfStdFlag K i F) = F.1 :=
  stdFlagOfDecoratedPerm_decoratedPermOfPair K F.spec
/-- Left-inverse identity: `decoratedPermOfStdFlag` recovers $p$. -/
theorem decoratedPermOfStdFlag_stdFlagOfDecoratedPerm (i : Fin n) (p : DecoratedPermAt n i) :
    decoratedPermOfStdFlag K i
      ⟨stdFlagOfDecoratedPerm K i p, isIStandardForm_stdFlagOfDecoratedPerm K i p⟩ = p :=
  stdFlagOfDecoratedPerm_injective K i (stdFlagOfDecoratedPerm_decoratedPermOfStdFlag K i
    ⟨stdFlagOfDecoratedPerm K i p, isIStandardForm_stdFlagOfDecoratedPerm K i p⟩)
end TheoremIStdProof

/-- Uniqueness of `(idx, isHat)` for any flag in $i$-standard form. -/
theorem StandardFlag.idx_isHat_unique {K : Type*} [Field K] {n : ℕ} {i : Fin n}
    (F : StandardFlag K i) {idx : Fin n → Fin n} {isHat : Fin n → Bool}
    (hw : (∀ k, isHat k = true → idx k < i) ∧ (∃ k, idx k = i ∧ isHat k = false) ∧
      (∀ k ℓ, idx k = i → isHat k = false → k < ℓ → isHat ℓ = false) ∧
      (∀ ℓ k, ℓ < k → isHat ℓ = true → isHat k = true → idx k < idx ℓ) ∧
      (∀ m : Fin (n + 1), F.1.subspace m = Submodule.span K
        ((fun k : Fin n ↦ stdOrHatVec K i (idx k) (isHat k)) '' {k : Fin n | k.val < m.val}))) :
    idx = F.idx ∧ isHat = F.isHat := by
  have hp : decoratedPermOfPair K hw = decoratedPermOfPair K F.spec :=
    stdFlagOfDecoratedPerm_injective K i ((stdFlagOfDecoratedPerm_decoratedPermOfPair K hw).trans
      (stdFlagOfDecoratedPerm_decoratedPermOfPair K F.spec).symm)
  have hidx : idx = F.idx := funext fun k ↦ by
    rw [← deltaCycle_decoratedPermOfPair_perm K hw k,
      ← deltaCycle_decoratedPermOfPair_perm K F.spec k, hp]
  refine ⟨hidx, funext fun k ↦ ?_⟩
  rw [← decide_mem_erase_delta_eq hw.1 (bijective_idx_of_isIStandardForm K hw.1 hw.2.1
      hw.2.2.2.2) k, ← decide_mem_erase_delta_eq F.spec.1 F.bijective_idx k]
  change decide (idx k ∈ (decoratedPermOfPair K hw).1.subset.erase i) =
    decide (F.idx k ∈ (decoratedPermOfPair K F.spec).1.subset.erase i)
  rw [congrFun hidx k, hp]

/-! ### Bijections, Theorem `\label{thm:istd}`, and special cases -/

section MainTheorems
variable (K : Type*) [Field K] {n : ℕ}

/-- Remark `\label{r:combinatorial}`: bijection $\widehat{\Sigma}_n(i) \simeq \text{StandardFlag}$.
-/
noncomputable def decoratedPermAtEquivStdFlag (i : Fin n) :
    DecoratedPermAt n i ≃ StandardFlag K i where
  toFun p := ⟨stdFlagOfDecoratedPerm K i p, isIStandardForm_stdFlagOfDecoratedPerm K i p⟩
  invFun := decoratedPermOfStdFlag K i
  left_inv := decoratedPermOfStdFlag_stdFlagOfDecoratedPerm K i
  right_inv F := Subtype.ext (stdFlagOfDecoratedPerm_decoratedPermOfStdFlag K i F)
/-- Evaluation of `decoratedPermAtEquivStdFlag`. -/
@[simp, grind =] theorem decoratedPermAtEquivStdFlag_apply (i : Fin n) (p : DecoratedPermAt n i) :
    (decoratedPermAtEquivStdFlag K i p : CompleteFlag K n (Fin n → K)) =
      stdFlagOfDecoratedPerm K i p := by rfl
/-- Evaluation of `(decoratedPermAtEquivStdFlag K i).symm`. -/
@[simp, grind =] theorem decoratedPermAtEquivStdFlag_symm_apply (i : Fin n) (F : StandardFlag K i) :
    (decoratedPermAtEquivStdFlag K i).symm F = decoratedPermOfStdFlag K i F := by rfl
/-- Theorem `\label{thm:istd}` and Remark `\label{p:std}`: canonical bijection between flags in
$i$-standard form and $S_i$-orbits on $\mathrm{Fl}_n(K^n)$ via `magyarStabOrbQuot`. -/
noncomputable def stdFlagEquivStabOrb (i : Fin n) : StandardFlag K i ≃
    MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K)) :=
  (decoratedPermAtEquivStdFlag K i).symm.trans (magyarStabOrbQuot K i)
/-- `stdFlagEquivStabOrb` sends $\mathcal{F}$ to $S_i \cdot \mathcal{F}$. -/
@[simp, grind =] theorem stdFlagEquivStabOrb_apply (i : Fin n) (F : StandardFlag K i) :
    stdFlagEquivStabOrb K i F = Quotient.mk'' F.1 := by
  change magyarStabOrbQuot K i (decoratedPermOfStdFlag K i F) = Quotient.mk'' F.1
  rw [stdFlagOfDecoratedPerm_mem_magyarStabOrb, stdFlagOfDecoratedPerm_decoratedPermOfStdFlag K i F]
/-- Compatibility of `stdFlagEquivStabOrb` and `decoratedPermAtEquivStdFlag` with
`magyarStabOrbQuot`. -/
theorem stdFlagEquivStabOrb_decoratedPermAtEquivStdFlag (i : Fin n) (p : DecoratedPermAt n i) :
    stdFlagEquivStabOrb K i (decoratedPermAtEquivStdFlag K i p) = magyarStabOrbQuot K i p := by
  rw [stdFlagEquivStabOrb, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- Theorem `\label{thm:istd}`: every $S_i$-orbit on $\mathrm{Fl}_n(K^n)$ contains a unique flag
in $i$-standard form. -/
theorem existsUnique_isIStandardForm_in_stabOrbit (i : Fin n) (F : CompleteFlag K n (Fin n → K)) :
    ∃! G : CompleteFlag K n (Fin n → K),
      G ∈ MulAction.orbit (borelLineStab K i) F ∧ IsIStandardForm K i G := by
  let S : StandardFlag K i := (stdFlagEquivStabOrb K i).symm (Quotient.mk'' F)
  have hSq : Quotient.mk'' S.1 = (Quotient.mk'' F :
      MulAction.orbitRel.Quotient (borelLineStab K i) _) :=
    (stdFlagEquivStabOrb_apply K i S).symm.trans ((stdFlagEquivStabOrb K i).apply_symm_apply _)
  refine ⟨S.1, ⟨Quotient.exact' hSq, S.2⟩, fun G ⟨hGorb, hGstd⟩ ↦ congrArg Subtype.val
    ((stdFlagEquivStabOrb K i).injective (show stdFlagEquivStabOrb K i ⟨G, hGstd⟩ =
      stdFlagEquivStabOrb K i S by rw [stdFlagEquivStabOrb_apply, stdFlagEquivStabOrb_apply, hSq]
                                   exact Quotient.sound' hGorb))⟩
/-- Uniqueness form of Theorem `\label{thm:istd}`: two $i$-standard flags in one $S_i$-orbit are
equal. -/
theorem isIStandardForm_unique_in_stabOrbit {i : Fin n} {F₁ F₂ : CompleteFlag K n (Fin n → K)}
    (h₁ : IsIStandardForm K i F₁) (h₂ : IsIStandardForm K i F₂)
    (horb : F₁ ∈ MulAction.orbit (borelLineStab K i) F₂) : F₁ = F₂ :=
  congrArg Subtype.val ((stdFlagEquivStabOrb K i).injective
    (show stdFlagEquivStabOrb K i ⟨F₁, h₁⟩ = stdFlagEquivStabOrb K i ⟨F₂, h₂⟩ by
      rw [stdFlagEquivStabOrb_apply, stdFlagEquivStabOrb_apply]; exact Quotient.sound' horb))

/-- Remark `\label{r:usual}`: for $i = \mathrm{last}$, `IsIStandardForm K (Fin.last m)` allows
hat vectors $\hat{e}_j = e_j + e_{\mathrm{last}}$ for all $j \ne \mathrm{last}$. -/
theorem isIStandardForm_last_iff {m : ℕ} (F : CompleteFlag K (m + 1) (Fin (m + 1) → K)) :
    IsIStandardForm K (Fin.last m) F ↔
      ∃ (idx : Fin (m + 1) → Fin (m + 1)) (isHat : Fin (m + 1) → Bool),
        (∀ k, isHat k = true → idx k ≠ Fin.last m) ∧ (∃ k, idx k = Fin.last m ∧ isHat k = false) ∧
        (∀ k ℓ, idx k = Fin.last m → isHat k = false → k < ℓ → isHat ℓ = false) ∧
        (∀ ℓ k, ℓ < k → isHat ℓ = true → isHat k = true → idx k < idx ℓ) ∧
        (∀ r : Fin (m + 2), F.subspace r = Submodule.span K
          ((fun k : Fin (m + 1) ↦ stdOrHatVec K (Fin.last m) (idx k) (isHat k)) ''
            {k : Fin (m + 1) | k.val < r.val})) := by
  have hlt (j : Fin (m + 1)) : j < Fin.last m ↔ j ≠ Fin.last m :=
    ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne (Fin.le_last j) hne⟩
  simp only [IsIStandardForm, hlt]
/-- Remark `\label{r:usual}` and Remark `\label{p:std}`: every $B_{n-1}$-orbit on
$\mathrm{Fl}_n(K^n)$ contains a unique flag in standard form (`Fin.last m`-standard form). -/
theorem existsUnique_isIStandardForm_in_topLeftBorelOrbit {m : ℕ}
    (F : CompleteFlag K (m + 1) (Fin (m + 1) → K)) :
    ∃! G : CompleteFlag K (m + 1) (Fin (m + 1) → K),
      G ∈ MulAction.orbit (topLeftBorel K m) F ∧ IsIStandardForm K (Fin.last m) G := by
  have horb_iff (G : CompleteFlag K (m + 1) (Fin (m + 1) → K)) :
      G ∈ MulAction.orbit (topLeftBorel K m) F ↔
        G ∈ MulAction.orbit (borelLineStab K (Fin.last m)) F := by
    have h1 := (topLeftBorelOrbitEquivLastStabOrbit K m).apply_eq_iff_eq
      (x := (Quotient.mk'' G : MulAction.orbitRel.Quotient (topLeftBorel K m) _))
      (y := (Quotient.mk'' F : MulAction.orbitRel.Quotient (topLeftBorel K m) _))
    simp only [topLeftBorelOrbitEquivLastStabOrbit_mk] at h1
    exact ⟨fun h ↦ Quotient.exact' (h1.2 (Quotient.sound' h)),
      fun h ↦ Quotient.exact' (h1.1 (Quotient.sound' h))⟩
  simpa [horb_iff] using existsUnique_isIStandardForm_in_stabOrbit K (Fin.last m) F
end MainTheorems

end Papers.arxiv_2502_10912
