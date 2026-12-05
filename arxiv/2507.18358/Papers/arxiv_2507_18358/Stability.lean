module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "Cuntz algebra automorphisms:
   transpositions", arXiv:2507.18358, https://arxiv.org/abs/2507.18358. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18358.Basic

/-!
# Stability Criteria and Transposition Conjugation Formulas

This module develops helper APIs for `InTensorRightOne` and `blockPerm`, the Brenti–Conti
stability criterion (`Lemma pan2-111`), the rank-one characterization on `Fin 3 → α`
(`Lemma pan2-1`), and the general transposition conjugation formulas used for transpositions in
`Equiv.Perm (Fin 3 → α)`, formalizing results from Junyao Pan, "Cuntz algebra automorphisms:
transpositions" (`arXiv:2507.18358`), under standard Lean axioms.

## Main declarations

- `castPerm_wordTensor_one_eq_blockPerm`, `castPerm_wordTensor_one`: evaluation and `blockPerm`
  identification for right-tensored identity permutations.
- `inTensorRightOne_iff_blockPerm`, `inTensorRightOne_mono_right`,
  `inTensorRightOne_implies_tail_fixed`, `inTensorRightOne_implies_prefix_indep`,
  `not_inTensorRightOne_of_tail_ne`, `not_inTensorRightOne_of_prefix_eq_head_ne`:
  characterization, monotonicity, and refutation criteria for `InTensorRightOne`.
- `isStablePermOfRankLE_succ_of_inTensorRightOne`, `inTensorRightOne_of_isStablePermOfRankLE_succ`,
  `isStablePerm_iff_exists_inTensorRightOne`,
  `not_isStablePerm_of_forall_exists_not_inTensorRightOne`: Brenti–Conti stability criteria.
- `isStablePermOfRank_one_iff`, `isStablePermOfRank_one_finOne`: rank-one criterion on words of
  length `3` and unconditional rank-one stability for words of length `1`.
- `conj_swap_eq`, `mul_swap_mul_inv_eq`, `conj_noncommProd`, `conj_noncommProd_swap`,
  `blockPerm_swap_one_mul_conj`, `psi_one_of_swap`, `blockPerm_swap_two_mul_conj`,
  `psi_two_of_swap`: transposition conjugation identities for $\Psi_1(u)$ and $\Psi_2(u)$.

## Source correspondence

- `Trans6.tex` Section 1 (line 156): `isStablePermOfRank_one_finOne`.
- `Trans6.tex` Section 2, Lemma `pan2-1` (lines 183–191): `isStablePermOfRank_one_iff`.
- `Trans6.tex` Section 2, Lemma `pan2-111` (lines 207–212, citing `[2, Proposition 4.4]`):
  `isStablePermOfRankLE_succ_of_inTensorRightOne`, `inTensorRightOne_of_isStablePermOfRankLE_succ`,
  and `isStablePerm_iff_exists_inTensorRightOne`.
- `Trans6.tex` Section 2, Lemmas `pan2-2` and `pan2-3` (lines 221–223, 229–232, 244):
  `psi_one_of_swap` and `psi_two_of_swap`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2507_18358

open scoped Function

section InTensorRightOneAPI

/-- Transporting `blockPerm m hm v` along a length equality `N = N'` preserves the slice
index `m` and permutation `v`. -/
theorem castPerm_blockPerm {N N' t m : ℕ} {α : Type*} (h : N = N')
    (hm : m + t ≤ N) (hm' : m + t ≤ N') (v : Equiv.Perm (Fin t → α)) :
    castPerm h (blockPerm m hm v) = blockPerm m hm' v := by
  subst h
  rw [castPerm_rfl]

/-- Tensoring `v` on the right with the identity permutation (cast to length `N`) equals
`blockPerm 0 _ v`. -/
theorem castPerm_wordTensor_one_eq_blockPerm {N m r : ℕ} {α : Type*} (h : m + r = N)
    (v : Equiv.Perm (Fin m → α)) :
    castPerm h (wordTensor v (1 : Equiv.Perm (Fin r → α))) =
      blockPerm 0 (by omega) v := by
  subst h
  rw [castPerm_rfl, blockPerm_zero_eq_wordTensor]

/-- Coordinatewise evaluation of a permutation of the form `v ⊗ 1^{⊗ r}` cast to length `N`. -/
theorem castPerm_wordTensor_one {N m r : ℕ} {α : Type*} (h : m + r = N)
    (v : Equiv.Perm (Fin m → α)) (w : Fin N → α) (i : Fin N) :
    castPerm h (wordTensor v (1 : Equiv.Perm (Fin r → α))) w i =
      if hi : i.1 < m then
        v (fun j : Fin m ↦ w ⟨j.1, by omega⟩) ⟨i.1, hi⟩
      else
        w i := by
  rw [castPerm_wordTensor_one_eq_blockPerm, blockPerm_apply]
  split_ifs with h₁ h₂
  · refine congrArg (fun f ↦ v f ⟨i.1, by omega⟩) ?_
    exact funext fun j ↦ congrArg w (Fin.ext (by simp))
  · omega
  · omega
  · rfl

/-- Evaluation of `castPerm h (wordTensor v 1)` at a coordinate `i.1 < m`. -/
theorem castPerm_wordTensor_one_of_lt {N m r : ℕ} {α : Type*} (h : m + r = N)
    (v : Equiv.Perm (Fin m → α)) (w : Fin N → α) {i : Fin N} (hi : i.1 < m) :
    castPerm h (wordTensor v (1 : Equiv.Perm (Fin r → α))) w i =
      v (fun j : Fin m ↦ w ⟨j.1, by omega⟩) ⟨i.1, hi⟩ := by
  rw [castPerm_wordTensor_one, dite_eq_left_of_eq_true (eq_true hi)]

/-- Evaluation of `castPerm h (wordTensor v 1)` at a coordinate `m ≤ i.1`. -/
theorem castPerm_wordTensor_one_of_ge {N m r : ℕ} {α : Type*} (h : m + r = N)
    (v : Equiv.Perm (Fin m → α)) (w : Fin N → α) {i : Fin N} (hi : m ≤ i.1) :
    castPerm h (wordTensor v (1 : Equiv.Perm (Fin r → α))) w i = w i := by
  rw [castPerm_wordTensor_one]
  split_ifs with hlt
  · omega
  · rfl

/-- Characterization of `InTensorRightOne` in terms of `blockPerm 0`. -/
theorem inTensorRightOne_iff_blockPerm {N m r : ℕ} {α : Type*} (h : m + r = N)
    (σ : Equiv.Perm (Fin N → α)) :
    InTensorRightOne h σ ↔
      ∃ v : Equiv.Perm (Fin m → α), σ = blockPerm 0 (by omega) v := by
  rw [inTensorRightOne_iff]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, castPerm_wordTensor_one_eq_blockPerm h v⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v, (castPerm_wordTensor_one_eq_blockPerm h v).symm⟩

/-- Monotonicity of `InTensorRightOne` with respect to enlarging the active prefix length `m`. -/
theorem inTensorRightOne_mono_right {N m m' r r' : ℕ} {α : Type*}
    (v : Equiv.Perm (Fin m → α)) (hm : m ≤ m') (h : m + r = N) (h' : m' + r' = N) :
    InTensorRightOne h' (castPerm h (wordTensor v (1 : Equiv.Perm (Fin r → α)))) := by
  rw [inTensorRightOne_iff]
  refine ⟨blockPerm (N := m') 0 (by omega) v, ?_⟩
  rw [wordTensor_blockPerm_one_general (by omega) v,
    castPerm_blockPerm h' (by omega) (by omega) v,
    castPerm_wordTensor_one_eq_blockPerm h v]

/-- If `σ` belongs to the prefix subgroup of length `m`, it also belongs to the prefix subgroup
of any larger length `m' ≥ m`. -/
theorem InTensorRightOne.mono {N m m' r r' : ℕ} {α : Type*}
    {h : m + r = N} {σ : Equiv.Perm (Fin N → α)}
    (hσ : InTensorRightOne h σ) (hm : m ≤ m') (h' : m' + r' = N) :
    InTensorRightOne h' σ := by
  rcases (inTensorRightOne_iff h σ).mp hσ with ⟨v, rfl⟩
  exact inTensorRightOne_mono_right v hm h h'

/-- Any permutation in `S([n]^m) ⊗ 1^{⊗ r}` fixes every coordinate at index `m ≤ i.1`. -/
theorem inTensorRightOne_implies_tail_fixed {N m r : ℕ} {α : Type*}
    {h : m + r = N} {σ : Equiv.Perm (Fin N → α)}
    (hσ : InTensorRightOne h σ) (w : Fin N → α) {i : Fin N} (hi : m ≤ i.1) :
    σ w i = w i := by
  rcases (inTensorRightOne_iff_blockPerm h σ).mp hσ with ⟨v, rfl⟩
  exact blockPerm_apply_of_ge 0 (by omega) v w (by omega)

/-- For any permutation in `S([n]^m) ⊗ 1^{⊗ r}`, the first `m` output coordinates depend only
on the first `m` input coordinates. -/
theorem inTensorRightOne_implies_prefix_indep {N m r : ℕ} {α : Type*}
    {h : m + r = N} {σ : Equiv.Perm (Fin N → α)}
    (hσ : InTensorRightOne h σ) {w₁ w₂ : Fin N → α}
    (hw : ∀ j : Fin m, w₁ ⟨j.1, by omega⟩ = w₂ ⟨j.1, by omega⟩) (j : Fin m) :
    σ w₁ ⟨j.1, by omega⟩ = σ w₂ ⟨j.1, by omega⟩ := by
  rcases (inTensorRightOne_iff_blockPerm h σ).mp hσ with ⟨v, rfl⟩
  have hj : (⟨j.1, by omega⟩ : Fin N) = ⟨0 + j.1, by omega⟩ := Fin.ext (by simp)
  rw [hj, blockPerm_apply_slice, blockPerm_apply_slice]
  refine congrArg (fun f ↦ v f j) (funext fun k ↦ ?_)
  simp only [zero_add]
  exact hw k

/-- If `σ` moves some coordinate at index `m ≤ i.1`, then `σ ∉ S([n]^m) ⊗ 1^{⊗ r}`. -/
theorem not_inTensorRightOne_of_tail_ne {N m r : ℕ} {α : Type*}
    (h : m + r = N) {σ : Equiv.Perm (Fin N → α)}
    (hne : ∃ (w : Fin N → α) (i : Fin N), m ≤ i.1 ∧ σ w i ≠ w i) :
    ¬ InTensorRightOne h σ := by
  intro hσ
  rcases hne with ⟨w, i, hi, hne⟩
  exact hne (inTensorRightOne_implies_tail_fixed hσ w hi)

/-- If two words agree on the first `m` coordinates while their images under `σ` differ on one
of the first `m` coordinates, then `σ ∉ S([n]^m) ⊗ 1^{⊗ r}`. -/
theorem not_inTensorRightOne_of_prefix_eq_head_ne {N m r : ℕ} {α : Type*}
    (h : m + r = N) {σ : Equiv.Perm (Fin N → α)}
    (hne : ∃ w₁ w₂ : Fin N → α,
      (∀ j : Fin m, w₁ ⟨j.1, by omega⟩ = w₂ ⟨j.1, by omega⟩) ∧
      ∃ j : Fin m, σ w₁ ⟨j.1, by omega⟩ ≠ σ w₂ ⟨j.1, by omega⟩) :
    ¬ InTensorRightOne h σ := by
  intro hσ
  rcases hne with ⟨w₁, w₂, hw, j, hne⟩
  exact hne (inTensorRightOne_implies_prefix_indep hσ hw j)

end InTensorRightOneAPI

section StabilityCriteria

/-- Any permutation stable of rank at most `k` is stable. -/
theorem IsStablePermOfRankLE.isStablePerm {t k : ℕ} {α : Type*}
    {u : Equiv.Perm (Fin t → α)} (h : IsStablePermOfRankLE u k) : IsStablePerm u := by
  rcases (isStablePermOfRankLE_iff u k).mp h with ⟨m, _, hm⟩
  exact (isStablePerm_iff u).mpr ⟨m, hm⟩

/-- Stability of rank at most `k` implies stability of rank at most `k'` for `k ≤ k'`. -/
theorem IsStablePermOfRankLE.mono {t k k' : ℕ} {α : Type*}
    {u : Equiv.Perm (Fin t → α)} (h : IsStablePermOfRankLE u k) (hk : k ≤ k') :
    IsStablePermOfRankLE u k' := by
  rcases (isStablePermOfRankLE_def u k).mp h with ⟨m, hm₁, hm₂, hl⟩
  exact (isStablePermOfRankLE_def u k').mpr ⟨m, hm₁, hm₂.trans hk, hl⟩

/-- Transporting `psi u n₁` along `n₁ = n₂` yields `psi u n₂`. -/
theorem psi_congr {t n₁ n₂ : ℕ} {α : Type*} (u : Equiv.Perm (Fin t → α)) (hn : n₁ = n₂) :
    psi u n₂ = castPerm (congrArg (t + ·) hn) (psi u n₁) := by
  subst hn
  rw [castPerm_rfl]

/-- If `psi u k` lies in `S([n]^{k+1}) ⊗ 1^{⊗ (t-1)}`, then `u` is stable of rank at most
`k + 1`. -/
theorem isStablePermOfRankLE_succ_of_inTensorRightOne {t k : ℕ} {α : Type*}
    (ht : 1 ≤ t) (u : Equiv.Perm (Fin t → α))
    (hk : InTensorRightOne (by omega : (k + 1) + (t - 1) = t + k) (psi u k)) :
    IsStablePermOfRankLE u (k + 1) := by
  rcases (inTensorRightOne_iff_blockPerm _ (psi u k)).mp hk with ⟨v, hv⟩
  have hstep : ∀ l : ℕ,
      psi u (k + l) = blockPerm (N := t + (k + l)) 0 (by omega) v := by
    intro l
    induction l with
    | zero => exact hv
    | succ l ih =>
      change psi u ((k + l) + 1) = blockPerm (N := t + ((k + l) + 1)) 0 (by omega) v
      rw [psi_succ, ih, wordTensor_blockPerm_one (by omega) v]
      have hcomm : Commute (blockPerm (N := t + (k + l + 1)) (k + l + 1) (by omega) u)
          (blockPerm (N := t + (k + l + 1)) 0 (by omega) v) := by
        refine commute_blockPerm_of_disjoint _ _ u v (Or.inr ?_)
        omega
      rw [← blockPerm_inv, mul_assoc, ← hcomm.eq, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [isStablePermOfRankLE_iff]
  refine ⟨k, le_rfl, fun l ↦ ?_⟩
  have hl := hstep (l + 1)
  have hidx : k + (l + 1) = (k + 1) + l := by omega
  rw [psi_congr u hidx, hl, hv, wordTensor_blockPerm_one_general (by omega) v,
    castPerm_blockPerm _ (by omega) (by omega) v,
    castPerm_blockPerm _ (by omega) (by omega) v]

/-- If `u` is stable of rank at most `k + 1`, then `psi u (k + 1)` lies in
`S([n]^{k+t}) ⊗ 1`. -/
theorem inTensorRightOne_of_isStablePermOfRankLE_succ {t k : ℕ} {α : Type*}
    (u : Equiv.Perm (Fin t → α)) (h : IsStablePermOfRankLE u (k + 1)) :
    InTensorRightOne (by omega : (k + t) + 1 = t + (k + 1)) (psi u (k + 1)) := by
  rcases (isStablePermOfRankLE_iff u (k + 1)).mp h with ⟨m, hm, hl⟩
  have heq := hl (k - m)
  have hidx : (m + 1) + (k - m) = k + 1 := by omega
  rw [psi_congr u hidx, heq, ← castPerm_trans]
  exact inTensorRightOne_mono_right (psi u m) (by omega) (by omega) (by omega)

/-- If `u` is stable of rank at most `k` and `t + k ≤ h + 1`, then `psi u h` lies in
`S([n]^{h+1}) ⊗ 1^{⊗ (t-1)}`. -/
theorem inTensorRightOne_of_isStablePermOfRankLE_ge {t k h : ℕ} {α : Type*}
    (ht : 1 ≤ t) (u : Equiv.Perm (Fin t → α)) (hu : IsStablePermOfRankLE u k)
    (hh : t + k ≤ h + 1) :
    InTensorRightOne (by omega : (h + 1) + (t - 1) = t + h) (psi u h) := by
  rcases (isStablePermOfRankLE_iff u k).mp hu with ⟨m, hm, hl⟩
  have heq := hl (h - (m + 1))
  have hidx : (m + 1) + (h - (m + 1)) = h := by omega
  rw [psi_congr u hidx, heq, ← castPerm_trans]
  exact inTensorRightOne_mono_right (psi u m) (by omega) (by omega) (by omega)

/-- If `u` is stable of rank at most `k` and `k ≤ h`, then `psi u h` lies in
`S([n]^{h+t-1}) ⊗ 1`. -/
theorem inTensorRightOne_last_of_isStablePermOfRankLE_ge {t k h : ℕ} {α : Type*}
    (ht : 1 ≤ t) (u : Equiv.Perm (Fin t → α)) (hu : IsStablePermOfRankLE u k)
    (hk : k ≤ h) :
    InTensorRightOne (by omega : (h + (t - 1)) + 1 = t + h) (psi u h) := by
  rcases (isStablePermOfRankLE_iff u k).mp hu with ⟨m, hm, hl⟩
  have heq := hl (h - (m + 1))
  have hidx : (m + 1) + (h - (m + 1)) = h := by omega
  rw [psi_congr u hidx, heq, ← castPerm_trans]
  exact inTensorRightOne_mono_right (psi u m) (by omega) (by omega) (by omega)

/-- A permutation `u` on `Fin t → α` (`1 ≤ t`) is stable if and only if there exists `h ≥ 1`
such that `psi u h` lies in `S([n]^{h+1}) ⊗ 1^{⊗ (t-1)}`. -/
theorem isStablePerm_iff_exists_inTensorRightOne {t : ℕ} {α : Type*}
    (ht : 1 ≤ t) (u : Equiv.Perm (Fin t → α)) :
    IsStablePerm u ↔
      ∃ h : ℕ, 1 ≤ h ∧ InTensorRightOne (by omega : (h + 1) + (t - 1) = t + h) (psi u h) := by
  constructor
  · intro hu
    rcases (isStablePerm_iff u).mp hu with ⟨k, hl⟩
    have hu' : IsStablePermOfRankLE u (k + 1) :=
      (isStablePermOfRankLE_iff u (k + 1)).mpr ⟨k, le_rfl, hl⟩
    refine ⟨t + k, by omega, inTensorRightOne_of_isStablePermOfRankLE_ge ht u hu' (by omega)⟩
  · rintro ⟨h, _, hh⟩
    exact (isStablePermOfRankLE_succ_of_inTensorRightOne ht u hh).isStablePerm

/-- Asymptotic non-stability criterion: if `psi u h ∉ S([n]^{h+1}) ⊗ 1^{⊗ (t-1)}` for
arbitrarily large `h ≥ 1`, then `u` is not stable. -/
theorem not_isStablePerm_of_forall_exists_not_inTensorRightOne {t : ℕ} {α : Type*}
    (ht : 1 ≤ t) (u : Equiv.Perm (Fin t → α))
    (hfreq : ∀ H : ℕ, ∃ h : ℕ, H ≤ h ∧ 1 ≤ h ∧
      ¬ InTensorRightOne (by omega : (h + 1) + (t - 1) = t + h) (psi u h)) :
    ¬ IsStablePerm u := by
  intro hu
  rcases (isStablePerm_iff u).mp hu with ⟨k, hl⟩
  have hu' : IsStablePermOfRankLE u (k + 1) :=
    (isStablePermOfRankLE_iff u (k + 1)).mpr ⟨k, le_rfl, hl⟩
  rcases hfreq (t + k) with ⟨h, hh, _, hnot⟩
  exact hnot (inTensorRightOne_of_isStablePermOfRankLE_ge ht u hu' (by omega))

/-- Variant asymptotic non-stability criterion using the rightmost single-factor subgroup
`S([n]^{h+t-1}) ⊗ 1`: if `psi u h ∉ S([n]^{h+t-1}) ⊗ 1` for arbitrarily large `h ≥ 1`, then `u`
is not stable. -/
theorem not_isStablePerm_of_forall_exists_not_inTensorRightOne_last {t : ℕ} {α : Type*}
    (ht : 1 ≤ t) (u : Equiv.Perm (Fin t → α))
    (hfreq : ∀ H : ℕ, ∃ h : ℕ, H ≤ h ∧ 1 ≤ h ∧
      ¬ InTensorRightOne (by omega : (h + (t - 1)) + 1 = t + h) (psi u h)) :
    ¬ IsStablePerm u := by
  intro hu
  rcases (isStablePerm_iff u).mp hu with ⟨k, hl⟩
  have hu' : IsStablePermOfRankLE u (k + 1) :=
    (isStablePermOfRankLE_iff u (k + 1)).mpr ⟨k, le_rfl, hl⟩
  rcases hfreq (k + 1) with ⟨h, hk, _, hnot⟩
  exact hnot (inTensorRightOne_last_of_isStablePermOfRankLE_ge ht u hu' hk)

/-- A permutation `u` on words of length `3` is stable of rank `1` if and only if
`psi u 1 = psi u 0 ⊗ 1` and `psi u 2 = psi u 1 ⊗ 1`. -/
theorem isStablePermOfRank_one_iff {α : Type*} (u : Equiv.Perm (Fin 3 → α)) :
    IsStablePermOfRank u 1 ↔
      psi u 1 = wordTensor (psi u 0) (1 : Equiv.Perm (Fin 1 → α)) ∧
        psi u 2 = wordTensor (psi u 1) (1 : Equiv.Perm (Fin 1 → α)) := by
  rw [isStablePermOfRank_one_iff_forall]
  constructor
  · intro h
    have h₁ : psi u 1 = wordTensor (psi u 0) (1 : Equiv.Perm (Fin 1 → α)) := by
      simpa [castPerm_rfl] using h 0
    refine ⟨h₁, ?_⟩
    have h₂ : psi u 2 = castPerm (by omega)
        (wordTensor (psi u 0) (1 : Equiv.Perm (Fin 2 → α))) := h 1
    have h₁' : wordTensor (psi u 0) (1 : Equiv.Perm (Fin 1 → α)) =
        blockPerm (N := 3 + 1) 0 (by omega) u⁻¹ := by
      rw [psi_zero, blockPerm_zero_eq_wordTensor]
    rw [h₂, h₁, h₁', wordTensor_blockPerm_one (by omega) u⁻¹,
      psi_zero, ← blockPerm_zero_eq_wordTensor (r := 2),
      castPerm_blockPerm _ (by omega) (by omega) u⁻¹]
  · rintro ⟨h₁, h₂⟩ l
    have hbase1 : psi u 1 = blockPerm (N := 3 + 1) 0 (by omega) u⁻¹ := by
      rw [h₁, psi_zero, blockPerm_zero_eq_wordTensor]
    have hbase2 : psi u 2 = blockPerm (N := 3 + 2) 0 (by omega) u⁻¹ := by
      rw [h₂, hbase1, wordTensor_blockPerm_one (by omega) u⁻¹]
    have hind : ∀ k : ℕ, 2 ≤ k → psi u k = blockPerm (N := 3 + k) 0 (by omega) u⁻¹ := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact hbase2
      | succ k hk ih =>
        rw [psi_succ, ih, wordTensor_blockPerm_one (by omega) u⁻¹]
        have hcomm : Commute (blockPerm (N := 3 + (k + 1)) (k + 1) (by omega) u)
            (blockPerm (N := 3 + (k + 1)) 0 (by omega) u⁻¹) := by
          refine commute_blockPerm_of_disjoint _ _ u u⁻¹ (Or.inr ?_)
          omega
        rw [← blockPerm_inv, mul_assoc, ← hcomm.eq, ← mul_assoc, inv_mul_cancel, one_mul]
    have hres : psi u (1 + l) = blockPerm (N := 3 + (1 + l)) 0 (by omega) u⁻¹ := by
      cases l with
      | zero => exact hbase1
      | succ l => exact hind (1 + (l + 1)) (by omega)
    rw [hres, psi_zero, ← blockPerm_zero_eq_wordTensor,
      castPerm_blockPerm _ (by omega) (by omega) u⁻¹]

/-- Every permutation `u` on words of length `1` (`t = 1`) is stable of rank `1`. -/
theorem isStablePermOfRank_one_finOne {α : Type*} (u : Equiv.Perm (Fin 1 → α)) :
    IsStablePermOfRank u 1 := by
  have hind : ∀ k : ℕ, psi u k = blockPerm (N := 1 + k) 0 (by omega) u⁻¹ := by
    intro k
    induction k with
    | zero =>
      ext w i
      rw [psi_zero, blockPerm_apply]
      split_ifs with h
      · have hi : i = 0 := Fin.eq_zero i
        subst hi
        exact congrArg (fun f ↦ u⁻¹ f 0) (funext fun j ↦ by rw [Fin.eq_zero j]; rfl)
      · exfalso; have := i.isLt; omega
    | succ k ih =>
      rw [psi_succ, ih, wordTensor_blockPerm_one (by omega) u⁻¹]
      have hcomm : Commute (blockPerm (N := 1 + (k + 1)) (k + 1) (by omega) u)
          (blockPerm (N := 1 + (k + 1)) 0 (by omega) u⁻¹) :=
        commute_blockPerm_of_disjoint _ _ u u⁻¹ (Or.inr (by omega))
      rw [← blockPerm_inv, mul_assoc, ← hcomm.eq, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [isStablePermOfRank_one_iff_forall]
  intro l
  rw [hind (1 + l), psi_zero, ← blockPerm_zero_eq_wordTensor,
    castPerm_blockPerm _ (by omega) (by omega) u⁻¹]

end StabilityCriteria

section SwapConjugation

/-- Conjugating a transposition `Equiv.swap p q` by `g⁻¹ ... g` gives
`Equiv.swap (g⁻¹ p) (g⁻¹ q)`. -/
theorem conj_swap_eq {β : Type*} [DecidableEq β] (g : Equiv.Perm β) (p q : β) :
    g⁻¹ * Equiv.swap p q * g = Equiv.swap (g⁻¹ p) (g⁻¹ q) := by
  ext x
  simp only [Equiv.Perm.mul_apply]
  by_cases hp : x = g⁻¹ p
  · subst hp; simp
  · by_cases hq : x = g⁻¹ q
    · subst hq; simp
    · have hp' : g x ≠ p := fun h ↦ hp (by rw [← h]; simp)
      have hq' : g x ≠ q := fun h ↦ hq (by rw [← h]; simp)
      rw [Equiv.swap_apply_of_ne_of_ne hp' hq', Equiv.swap_apply_of_ne_of_ne hp hq]
      simp

/-- Conjugating a transposition `Equiv.swap p q` by `g ... g⁻¹` gives
`Equiv.swap (g p) (g q)`. -/
theorem mul_swap_mul_inv_eq {β : Type*} [DecidableEq β] (g : Equiv.Perm β) (p q : β) :
    g * Equiv.swap p q * g⁻¹ = Equiv.swap (g p) (g q) := by
  simpa using conj_swap_eq g⁻¹ p q

/-- Pairwise commutativity is preserved under conjugation by `g⁻¹ ... g`. -/
theorem conj_noncommProd_commute {ι G : Type*} [Group G] (g : G) (s : Set ι) (f : ι → G)
    (hf : s.Pairwise (Commute on f)) :
    s.Pairwise (Commute on fun x ↦ g⁻¹ * f x * g) := by
  intro x hx y hy hxy
  have hcomm : f x * f y = f y * f x := hf hx hy hxy
  change (g⁻¹ * f x * g) * (g⁻¹ * f y * g) = (g⁻¹ * f y * g) * (g⁻¹ * f x * g)
  calc
    (g⁻¹ * f x * g) * (g⁻¹ * f y * g)
        = g⁻¹ * (f x * (g * g⁻¹) * f y) * g := by simp only [mul_assoc]
    _ = g⁻¹ * (f x * f y) * g := by simp only [mul_inv_cancel, mul_one]
    _ = g⁻¹ * (f y * f x) * g := by rw [hcomm]
    _ = g⁻¹ * (f y * (g * g⁻¹) * f x) * g := by simp only [mul_inv_cancel, mul_one]
    _ = (g⁻¹ * f y * g) * (g⁻¹ * f x * g) := by simp only [mul_assoc]

/-- Conjugation by `g⁻¹ ... g` distributes over a commuting product `Finset.noncommProd`. -/
theorem conj_noncommProd {ι G : Type*} [Group G] (g : G) (s : Finset ι) (f : ι → G)
    (hs : (s : Set ι).Pairwise (Commute on f)) :
    g⁻¹ * s.noncommProd f hs * g =
      s.noncommProd (fun x ↦ g⁻¹ * f x * g) (conj_noncommProd_commute g s f hs) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hs' : (s : Set ι).Pairwise (Commute on f) :=
      hs.mono (Finset.coe_subset.mpr (Finset.subset_insert x s))
    rw [Finset.noncommProd_insert_of_notMem s x f hs hx,
      Finset.noncommProd_insert_of_notMem s x (fun y ↦ g⁻¹ * f y * g) _ hx]
    calc
      g⁻¹ * (f x * s.noncommProd f hs') * g
          = (g⁻¹ * f x * g) * (g⁻¹ * s.noncommProd f hs' * g) := by
            simp only [mul_assoc, mul_inv_cancel_left]
      _ = (g⁻¹ * f x * g) * s.noncommProd (fun y ↦ g⁻¹ * f y * g) _ := by
            rw [ih hs']

/-- Pairwise commutativity of transpositions is preserved under conjugation by `g⁻¹`. -/
theorem conj_noncommProd_swap_commute {ι β : Type*} [DecidableEq β]
    (g : Equiv.Perm β) (s : Set ι) (p q : ι → β)
    (hf : s.Pairwise (Commute on fun x ↦ Equiv.swap (p x) (q x))) :
    s.Pairwise (Commute on fun x ↦ Equiv.swap (g⁻¹ (p x)) (g⁻¹ (q x))) := by
  intro x hx y hy hxy
  have h := conj_noncommProd_commute g s (fun x ↦ Equiv.swap (p x) (q x)) hf hx hy hxy
  simpa only [Function.onFun, conj_swap_eq] using h

/-- Conjugating a commuting product of transpositions by `g⁻¹ ... g` conjugates each endpoint
by `g⁻¹`. -/
theorem conj_noncommProd_swap {ι β : Type*} [DecidableEq β]
    (g : Equiv.Perm β) (s : Finset ι) (p q : ι → β)
    (hs : (s : Set ι).Pairwise (Commute on fun x ↦ Equiv.swap (p x) (q x))) :
    g⁻¹ * s.noncommProd (fun x ↦ Equiv.swap (p x) (q x)) hs * g =
      s.noncommProd (fun x ↦ Equiv.swap (g⁻¹ (p x)) (g⁻¹ (q x)))
        (conj_noncommProd_swap_commute g s p q hs) := by
  rw [conj_noncommProd g s (fun x ↦ Equiv.swap (p x) (q x)) hs]
  exact Finset.noncommProd_congr rfl (fun x _ ↦ conj_swap_eq g (p x) (q x)) _

/-- Reindexing a commuting `Finset.univ.noncommProd` along an equivalence `ι ≃ κ`. -/
theorem noncommProd_univ_equiv {ι κ M : Type*} [Monoid M] [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (f : κ → M)
    (hf : (Set.univ : Set κ).Pairwise (Commute on f)) :
    Finset.univ.noncommProd (f ∘ e)
        (fun _ _ _ _ hxy ↦ hf (Set.mem_univ _) (Set.mem_univ _) (e.injective.ne hxy)) =
      Finset.univ.noncommProd f (hf.mono (Set.subset_univ _)) := by
  classical
  have haux : ∀ (s : Finset ι)
      (hs : (s : Set ι).Pairwise (Commute on (f ∘ e)))
      (hs' : ((s.map e.toEmbedding : Finset κ) : Set κ).Pairwise (Commute on f)),
      s.noncommProd (f ∘ e) hs = (s.map e.toEmbedding).noncommProd f hs' := by
    intro s hs hs'
    induction s using Finset.cons_induction with
    | empty => simp only [Finset.noncommProd_empty, Finset.map_empty]
    | cons x s hx ih =>
      have hs₁ : (s : Set ι).Pairwise (Commute on (f ∘ e)) :=
        hs.mono (Finset.coe_subset.mpr (Finset.subset_cons hx))
      have hnot : e x ∉ s.map e.toEmbedding := by simp [hx]
      have hs₂ : ((s.map e.toEmbedding : Finset κ) : Set κ).Pairwise (Commute on f) :=
        hs'.mono (Finset.coe_subset.mpr (by rw [Finset.map_cons]; exact Finset.subset_cons hnot))
      rw [Finset.noncommProd_cons, ih hs₁ hs₂]
      symm
      refine (Finset.noncommProd_congr (Finset.map_cons e.toEmbedding x s hx)
        (fun _ _ ↦ rfl) _).trans ?_
      exact Finset.noncommProd_cons (s.map e.toEmbedding) (e x) f hnot _
  have huniv : Finset.univ.map e.toEmbedding = (Finset.univ : Finset κ) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
    exact ⟨e.symm k, e.apply_symm_apply k⟩
  refine (haux Finset.univ _
    (by rw [huniv]; exact hf.mono (Set.subset_univ _))).trans ?_
  exact Finset.noncommProd_congr huniv (fun _ _ ↦ rfl) _

/-- Reassociating `Fin.append a ![x]` into head `![a 0]` and tail `![a 1, a 2, x]`. -/
theorem fin_append_head_tail_finOne {α : Type*} (a : Fin 3 → α) (x : α) :
    Fin.append a ![x] = Fin.append ![a 0] ![a 1, a 2, x] := by
  ext ⟨i, hi⟩
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => omega

/-- Reassociating `Fin.append a ![x, y]` into head `![a 0, a 1]` and tail `![a 2, x, y]`. -/
theorem fin_append_head_tail_finTwo {α : Type*} (a : Fin 3 → α) (x y : α) :
    Fin.append a ![x, y] = Fin.append ![a 0, a 1] ![a 2, x, y] := by
  ext ⟨i, hi⟩
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | _ + 5 => omega

/-- Action of `blockPerm 1 _ v` on `Fin.append a ![x]`. -/
theorem blockPerm_one_apply_append_finOne {α : Type*} (v : Equiv.Perm (Fin 3 → α))
    (a : Fin 3 → α) (x : α) :
    blockPerm (N := 3 + 1) 1 (by omega) v (Fin.append a ![x]) =
      Fin.append ![a 0] (v ![a 1, a 2, x]) := by
  have h : blockPerm (N := 1 + 3) 1 (le_refl (1 + 3)) v =
      wordTensor (1 : Equiv.Perm (Fin 1 → α)) v :=
    blockPerm_add_self_eq_wordTensor v
  rw [fin_append_head_tail_finOne]
  change (blockPerm (N := 1 + 3) 1 (le_refl (1 + 3)) v) (Fin.append ![a 0] ![a 1, a 2, x]) = _
  rw [h, wordTensor_apply_append, Equiv.Perm.one_apply]

/-- Action of `blockPerm 2 _ v` on `Fin.append a ![x, y]`. -/
theorem blockPerm_two_apply_append_finTwo {α : Type*} (v : Equiv.Perm (Fin 3 → α))
    (a : Fin 3 → α) (x y : α) :
    blockPerm (N := 3 + 2) 2 (by omega) v (Fin.append a ![x, y]) =
      Fin.append ![a 0, a 1] (v ![a 2, x, y]) := by
  have h : blockPerm (N := 2 + 3) 2 (le_refl (2 + 3)) v =
      wordTensor (1 : Equiv.Perm (Fin 2 → α)) v :=
    blockPerm_add_self_eq_wordTensor v
  rw [fin_append_head_tail_finTwo]
  change (blockPerm (N := 2 + 3) 2 (le_refl (2 + 3)) v)
    (Fin.append ![a 0, a 1] ![a 2, x, y]) = _
  rw [h, wordTensor_apply_append, Equiv.Perm.one_apply]

/-- Pairwise commutativity of the swaps appearing in the conjugated expansion of
`(Equiv.swap a b) ⊗ 1`. -/
theorem psi_one_of_swap_commute {α : Type*} [DecidableEq α]
    {a b : Fin 3 → α} (hab : a ≠ b) (v : Equiv.Perm (Fin 3 → α)) :
    (Set.univ : Set α).Pairwise (Commute on fun x : α ↦
      Equiv.swap (Fin.append ![a 0] (v ![a 1, a 2, x]))
        (Fin.append ![b 0] (v ![b 1, b 2, x]))) := by
  have h := conj_noncommProd_swap_commute
    (blockPerm (N := 3 + 1) 1 (by omega) v⁻¹) Set.univ
    (fun x : α ↦ Fin.append a ![x]) (fun x : α ↦ Fin.append b ![x])
    (wordTensor_swap_one_finOne_commute hab)
  intro x hx y hy hxy
  have hxy' := h hx hy hxy
  have hinv : (blockPerm (N := 3 + 1) 1 (by omega) v⁻¹)⁻¹ =
      blockPerm (N := 3 + 1) 1 (by omega) v := by
    rw [blockPerm_inv, inv_inv]
  simpa only [Function.onFun, hinv, blockPerm_one_apply_append_finOne] using hxy'

/-- Conjugating `(Equiv.swap a b) ⊗ 1` by `blockPerm 1 _ v` yields the explicit product of
conjugated transpositions. -/
theorem blockPerm_swap_one_mul_conj {α : Type*} [Fintype α] [DecidableEq α]
    {a b : Fin 3 → α} (hab : a ≠ b) (v : Equiv.Perm (Fin 3 → α)) :
    blockPerm 1 (by omega) v⁻¹ *
        wordTensor (Equiv.swap a b) (1 : Equiv.Perm (Fin 1 → α)) *
        blockPerm 1 (by omega) v =
      Finset.univ.noncommProd
        (fun x : α ↦ Equiv.swap (Fin.append ![a 0] (v⁻¹ ![a 1, a 2, x]))
          (Fin.append ![b 0] (v⁻¹ ![b 1, b 2, x])))
        ((psi_one_of_swap_commute hab v⁻¹).mono (Set.subset_univ _)) := by
  rw [wordTensor_swap_one_finOne hab, ← blockPerm_inv, conj_noncommProd_swap]
  refine Finset.noncommProd_congr rfl (fun x _ ↦ ?_) _
  rw [blockPerm_inv, blockPerm_one_apply_append_finOne, blockPerm_one_apply_append_finOne]

/-- Explicit transposition product formula for `psi (Equiv.swap a b) 1`. -/
theorem psi_one_of_swap {α : Type*} [Fintype α] [DecidableEq α]
    {a b : Fin 3 → α} (hab : a ≠ b) :
    psi (Equiv.swap a b) 1 =
      Finset.univ.noncommProd
        (fun x : α ↦ Equiv.swap (Fin.append ![a 0] (Equiv.swap a b ![a 1, a 2, x]))
          (Fin.append ![b 0] (Equiv.swap a b ![b 1, b 2, x])))
        ((psi_one_of_swap_commute hab (Equiv.swap a b)).mono (Set.subset_univ _)) := by
  rw [psi_one, Equiv.swap_inv]
  simpa only [Equiv.swap_inv] using blockPerm_swap_one_mul_conj hab (Equiv.swap a b)

/-- Pairwise commutativity of the swaps appearing in the conjugated expansion of
`(Equiv.swap a b) ⊗ 1 ⊗ 1`. -/
theorem psi_two_of_swap_commute {α : Type*} [DecidableEq α]
    {a b : Fin 3 → α} (hab : a ≠ b) (v : Equiv.Perm (Fin 3 → α)) :
    (Set.univ : Set (α × α)).Pairwise (Commute on fun p : α × α ↦
      Equiv.swap (Fin.append ![a 0, a 1] (v ![a 2, p.1, p.2]))
        (Fin.append ![b 0, b 1] (v ![b 2, p.1, p.2]))) := by
  have h := conj_noncommProd_swap_commute
    (blockPerm (N := 3 + 2) 2 (by omega) v⁻¹) Set.univ
    (fun p : α × α ↦ Fin.append a ![p.1, p.2])
    (fun p : α × α ↦ Fin.append b ![p.1, p.2])
    (wordTensor_swap_one_finTwo_commute hab)
  intro p hp q hq hpq
  have hpq' := h hp hq hpq
  have hinv : (blockPerm (N := 3 + 2) 2 (by omega) v⁻¹)⁻¹ =
      blockPerm (N := 3 + 2) 2 (by omega) v := by
    rw [blockPerm_inv, inv_inv]
  simpa only [Function.onFun, hinv, blockPerm_two_apply_append_finTwo] using hpq'

/-- Conjugating `(Equiv.swap a b) ⊗ 1 ⊗ 1` by `blockPerm 2 _ v` yields the explicit product
of conjugated transpositions. -/
theorem blockPerm_swap_two_mul_conj {α : Type*} [Fintype α] [DecidableEq α]
    {a b : Fin 3 → α} (hab : a ≠ b) (v : Equiv.Perm (Fin 3 → α)) :
    blockPerm 2 (by omega) v⁻¹ *
        wordTensor (wordTensor (Equiv.swap a b) (1 : Equiv.Perm (Fin 1 → α)))
          (1 : Equiv.Perm (Fin 1 → α)) *
        blockPerm 2 (by omega) v =
      Finset.univ.noncommProd
        (fun p : α × α ↦ Equiv.swap (Fin.append ![a 0, a 1] (v⁻¹ ![a 2, p.1, p.2]))
          (Fin.append ![b 0, b 1] (v⁻¹ ![b 2, p.1, p.2])))
        ((psi_two_of_swap_commute hab v⁻¹).mono (Set.subset_univ _)) := by
  rw [wordTensor_swap_one_finTwo hab, ← blockPerm_inv, conj_noncommProd_swap]
  refine Finset.noncommProd_congr rfl (fun p _ ↦ ?_) _
  rw [blockPerm_inv, blockPerm_two_apply_append_finTwo, blockPerm_two_apply_append_finTwo]

/-- Explicit transposition product formula for `psi (Equiv.swap a b) 2` assuming
`psi (Equiv.swap a b) 1 = psi (Equiv.swap a b) 0 ⊗ 1`. -/
theorem psi_two_of_swap {α : Type*} [Fintype α] [DecidableEq α]
    {a b : Fin 3 → α} (hab : a ≠ b)
    (h₁ : psi (Equiv.swap a b) 1 =
      wordTensor (psi (Equiv.swap a b) 0) (1 : Equiv.Perm (Fin 1 → α))) :
    psi (Equiv.swap a b) 2 =
      Finset.univ.noncommProd
        (fun p : α × α ↦ Equiv.swap (Fin.append ![a 0, a 1] (Equiv.swap a b ![a 2, p.1, p.2]))
          (Fin.append ![b 0, b 1] (Equiv.swap a b ![b 2, p.1, p.2])))
        ((psi_two_of_swap_commute hab (Equiv.swap a b)).mono (Set.subset_univ _)) := by
  rw [psi_two, h₁, psi_zero, Equiv.swap_inv]
  simpa only [Equiv.swap_inv] using blockPerm_swap_two_mul_conj hab (Equiv.swap a b)

/-- If the slice `[m, m + t)` of `w` differs from both `a` and `b`, then
`blockPerm m hm (Equiv.swap a b)` fixes `w`. -/
theorem blockPerm_swap_eq_self_of_ne {N t : ℕ} {α : Type*} [DecidableEq α]
    {m : ℕ} (hm : m + t ≤ N) (a b : Fin t → α) (w : Fin N → α)
    (ha : (fun j : Fin t ↦ w ⟨m + j.1, by omega⟩) ≠ a)
    (hb : (fun j : Fin t ↦ w ⟨m + j.1, by omega⟩) ≠ b) :
    blockPerm m hm (Equiv.swap a b) w = w := by
  ext i
  rw [blockPerm_apply]
  split_ifs with h
  · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    exact congrArg w (Fin.ext (by dsimp; omega))
  · rfl

end SwapConjugation

end Papers.arxiv_2507_18358
