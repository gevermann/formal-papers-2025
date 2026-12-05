module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miklos Bona, "Stack-sorting preimages and
   0-1-trees", arXiv:2505.18295, https://arxiv.org/abs/2505.18295, DOI:
   https://doi.org/10.46298/dmtcs.16393. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns
public import PaperLib.Combinatorics.PermutationPattern.StackSort

/-!
# Left-to-Right Extremal Characterization and Maximum-Entry Gluing

This module develops the structural permutation lemmas underlying Section 3 of Miklós Bóna,
*Stack-sorting preimages and 0-1 trees* (`arXiv:2505.18295`, DMTCS vol. 28:1, 2026):

1. **Left-to-right maxima/minima characterization of $\mathrm{Av}_n(132, 312)$**:
   `mem_avoids132And312_iff_lrMax_or_lrMin` proves that a permutation in $S_n$ avoids both $132$
   and $312$ if and only if every position is either a left-to-right maximum or a left-to-right
   minimum, and `card_avoids132And312` deduces $|\mathrm{Av}_n(132, 312)| = 2^{n - 1}$ for all
   $n \ge 1$.
2. **Splitting and gluing at the maximum entry**:
   `gluePerm`, `leftValueSet`, `leftStandardize`, and `rightStandardize` decompose any
   permutation $p \in S_{m + 1}$ with $p(\mathrm{pos}) = m$ into its left value set
   $S \subseteq \{0, \dots, m - 1\}$ and standardized blocks $\ell \in S_{\mathrm{pos}}$ and
   $r \in S_{m - \mathrm{pos}}$, and compute the stack-sorting image $s(p)$ via
   `ofFn_gluePerm_stackSort`.
3. **The two admissible value sets $S_{\min}(x_0)$ and $S_{\max}(x_0)$**:
   `lrMinValueSet` and `lrMaxValueSet` formalize the two contiguous value blocks forced by the
   left-to-right extremal condition at the boundary of $s(R)$.

## Main declarations

- `Papers.arxiv_2505_18295.avoids132And312`: the finite set
  $\mathrm{Av}_n(132, 312) \subseteq S_n$.
- `Papers.arxiv_2505_18295.IsLRMax`, `Papers.arxiv_2505_18295.IsLRMin`: left-to-right
  maximum and minimum predicates.
- `Papers.arxiv_2505_18295.mem_avoids132And312_iff_lrMax_or_lrMin`,
  `Papers.arxiv_2505_18295.card_avoids132And312`: characterization and count $2^{n - 1}$.
- `Papers.arxiv_2505_18295.card_compl_fin`, `Papers.arxiv_2505_18295.gluePerm`,
  `Papers.arxiv_2505_18295.leftValueSet`, `Papers.arxiv_2505_18295.leftStandardize`,
  `Papers.arxiv_2505_18295.rightStandardize`:
  complement cardinality and bijective decomposition around the global maximum.
- `Papers.arxiv_2505_18295.lrMinValueSet`, `Papers.arxiv_2505_18295.lrMaxValueSet`: the two
  admissible left value sets in Theorem 3.1.

## Source correspondence

Corresponds to Section 3 and Figure 2 of
`0-1-trees_final.tex`:
- Left-to-right maxima/minima characterization and $2^{n-1}$ count:
  `mem_avoids132And312_iff_lrMax_or_lrMin` and `card_avoids132And312`.
- Maximum-entry decomposition and two-choice value sets: `gluePerm`, `ofFn_gluePerm_stackSort`,
  `lrMinValueSet`, and `lrMaxValueSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_18295

open Equiv

/-! ### The pattern-avoidance set $\mathrm{Av}_n(132, 312)$ -/

/-- The finite set $\mathrm{Av}_n(132, 312)$ of permutations in $S_n$ that simultaneously avoid
the classical patterns $132$ and $312$. -/
def avoids132And312 (n : ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun ω ↦
    ω.AvoidsPattern PatternPerm.perm132 ∧ ω.AvoidsPattern PatternPerm.perm312

@[simp, grind =]
theorem mem_avoids132And312_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω ∈ avoids132And312 n ↔
      ω.AvoidsPattern PatternPerm.perm132 ∧ ω.AvoidsPattern PatternPerm.perm312 := by
  simp [avoids132And312]

/-! ### Left-to-right maxima/minima characterization of $\mathrm{Av}_n(132, 312)$ -/

/-- Position `k : Fin n` is a left-to-right maximum of `ω : Perm (Fin n)` if `ω j ≤ ω k` for all
`j ≤ k`. -/
def IsLRMax {n : ℕ} (ω : Perm (Fin n)) (k : Fin n) : Prop :=
  ∀ j : Fin n, j ≤ k → ω j ≤ ω k

/-- Position `k : Fin n` is a left-to-right minimum of `ω : Perm (Fin n)` if `ω k ≤ ω j` for all
`j ≤ k`. -/
def IsLRMin {n : ℕ} (ω : Perm (Fin n)) (k : Fin n) : Prop :=
  ∀ j : Fin n, j ≤ k → ω k ≤ ω j

theorem isLRMax_def {n : ℕ} (ω : Perm (Fin n)) (k : Fin n) :
    IsLRMax ω k ↔ ∀ j : Fin n, j ≤ k → ω j ≤ ω k := Iff.rfl

theorem isLRMin_def {n : ℕ} (ω : Perm (Fin n)) (k : Fin n) :
    IsLRMin ω k ↔ ∀ j : Fin n, j ≤ k → ω k ≤ ω j := Iff.rfl

/-- The leftmost position of a nonempty permutation is always a left-to-right maximum. -/
theorem isLRMax_zero {n : ℕ} (hn : 0 < n) (ω : Perm (Fin n)) : IsLRMax ω ⟨0, hn⟩ := by
  intro j hj
  have hj0 : j = ⟨0, hn⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
  subst hj0
  exact le_rfl

/-- The leftmost position of a nonempty permutation is always a left-to-right minimum. -/
theorem isLRMin_zero {n : ℕ} (hn : 0 < n) (ω : Perm (Fin n)) : IsLRMin ω ⟨0, hn⟩ := by
  intro j hj
  have hj0 : j = ⟨0, hn⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
  subst hj0
  exact le_rfl

/-- No position strictly to the right of index `0` can be both a left-to-right maximum and a
left-to-right minimum of a permutation. -/
theorem not_isLRMax_and_isLRMin {n : ℕ} {ω : Perm (Fin n)} {k : Fin n} (hk : 0 < k.val) :
    ¬ (IsLRMax ω k ∧ IsLRMin ω k) := by
  rintro ⟨hmax, hmin⟩
  have hn : 0 < n := Nat.lt_trans hk k.isLt
  have hle : (⟨0, hn⟩ : Fin n) ≤ k := Nat.zero_le k.val
  have heq : ω ⟨0, hn⟩ = ω k := le_antisymm (hmax _ hle) (hmin _ hle)
  have h0k : (⟨0, hn⟩ : Fin n) = k := ω.injective heq
  have : (0 : ℕ) = k.val := congrArg Fin.val h0k
  omega

/-- A permutation avoids both `132` and `312` if and only if every position is either a
left-to-right maximum or a left-to-right minimum. -/
theorem mem_avoids132And312_iff_lrMax_or_lrMin {n : ℕ} (ω : Perm (Fin n)) :
    ω ∈ avoids132And312 n ↔ ∀ k : Fin n, IsLRMax ω k ∨ IsLRMin ω k := by
  rw [mem_avoids132And312_iff, Perm.avoidsPattern_perm132_iff, Perm.avoidsPattern_perm312_iff]
  constructor
  · rintro ⟨hav132, hav312⟩ k
    by_contra hneither
    rw [not_or] at hneither
    rcases hneither with ⟨hnmax, hnmin⟩
    simp only [IsLRMax, not_forall, not_le] at hnmax
    simp only [IsLRMin, not_forall, not_le] at hnmin
    obtain ⟨j₁, hj₁k, hkj₁⟩ := hnmax
    obtain ⟨j₂, hj₂k, hj₂k_val⟩ := hnmin
    have hj₁_lt : j₁ < k := lt_of_le_of_ne hj₁k (fun h ↦ by subst h; exact lt_irrefl _ hkj₁)
    have hj₂_lt : j₂ < k := lt_of_le_of_ne hj₂k (fun h ↦ by subst h; exact lt_irrefl _ hj₂k_val)
    have hj_ne : j₁ ≠ j₂ := fun h ↦ by subst h; exact lt_asymm hkj₁ hj₂k_val
    rcases lt_or_gt_of_ne hj_ne with h12 | h21
    · exact hav312 j₁ j₂ k h12 hj₂_lt ⟨hj₂k_val, hkj₁⟩
    · exact hav132 j₂ j₁ k h21 hj₁_lt ⟨hj₂k_val, hkj₁⟩
  · intro hlr
    refine ⟨fun i j k hij hjk ⟨hik, hkj⟩ ↦ ?_, fun i j k hij hjk ⟨hjk_v, hki⟩ ↦ ?_⟩
    · rcases hlr k with hmax | hmin
      · exact not_lt_of_ge (hmax j hjk.le) hkj
      · exact not_lt_of_ge (hmin i (hij.trans hjk).le) hik
    · rcases hlr k with hmax | hmin
      · exact not_lt_of_ge (hmax i (hij.trans hjk).le) hki
      · exact not_lt_of_ge (hmin j hjk.le) hjk_v

private theorem isLRMax_last_iff_apply_last {m : ℕ} (ω : Perm (Fin (m + 1))) :
    IsLRMax ω (Fin.last m) ↔ ω (Fin.last m) = Fin.last m := by
  constructor
  · intro hmax
    have hle := hmax (ω.symm (Fin.last m)) (Fin.le_last _)
    rw [ω.apply_symm_apply] at hle
    exact le_antisymm (Fin.le_last _) hle
  · intro hlast j _
    rw [hlast]
    exact Fin.le_last _

private theorem isLRMin_last_iff_apply_last {m : ℕ} (ω : Perm (Fin (m + 1))) :
    IsLRMin ω (Fin.last m) ↔ ω (Fin.last m) = 0 := by
  constructor
  · intro hmin
    have hle := hmin (ω.symm 0) (Fin.le_last _)
    rw [ω.apply_symm_apply] at hle
    exact le_antisymm hle (Fin.zero_le _)
  · intro hzero j _
    rw [hzero]
    exact Fin.zero_le _

private def restrictInitPerm {m : ℕ} (ω : Perm (Fin (m + 1)))
    (hlast : ω (Fin.last m) = Fin.last m) : Perm (Fin m) where
  toFun i := ⟨(ω i.castSucc).val, by
    have hne : ω i.castSucc ≠ Fin.last m :=
      hlast ▸ ω.injective.ne (Fin.castSucc_ne_last i)
    have hlt := (ω i.castSucc).isLt
    have hval_ne : (ω i.castSucc).val ≠ m := fun h ↦ hne (Fin.ext h)
    omega⟩
  invFun y := ⟨(ω.symm y.castSucc).val, by
    have hsymm_last : ω.symm (Fin.last m) = Fin.last m :=
      (Equiv.symm_apply_eq ω).mpr hlast.symm
    have hne : ω.symm y.castSucc ≠ Fin.last m :=
      hsymm_last ▸ ω.symm.injective.ne (Fin.castSucc_ne_last y)
    have hlt := (ω.symm y.castSucc).isLt
    have hval_ne : (ω.symm y.castSucc).val ≠ m := fun h ↦ hne (Fin.ext h)
    omega⟩
  left_inv i := by
    apply Fin.ext
    have hcast : (⟨(ω i.castSucc).val, _⟩ : Fin (m + 1)) = ω i.castSucc := Fin.ext rfl
    simp [hcast]
  right_inv y := by
    apply Fin.ext
    have hcast : (⟨(ω.symm y.castSucc).val, _⟩ : Fin (m + 1)) = ω.symm y.castSucc := Fin.ext rfl
    simp [hcast]

private theorem restrictInitPerm_castSucc {m : ℕ} (ω : Perm (Fin (m + 1)))
    (hlast : ω (Fin.last m) = Fin.last m) (i : Fin m) :
    (restrictInitPerm ω hlast i).castSucc = ω i.castSucc :=
  Fin.ext rfl

private theorem mem_avoids132And312_of_apply_last_eq {m : ℕ} (ω : Perm (Fin (m + 1)))
    (hlast : ω (Fin.last m) = Fin.last m) :
    ω ∈ avoids132And312 (m + 1) ↔ restrictInitPerm ω hlast ∈ avoids132And312 m := by
  rw [mem_avoids132And312_iff_lrMax_or_lrMin, mem_avoids132And312_iff_lrMax_or_lrMin]
  constructor
  · intro h i
    rcases h i.castSucc with hmax | hmin
    · left
      intro j hj
      have hle : (restrictInitPerm ω hlast j).castSucc ≤ (restrictInitPerm ω hlast i).castSucc := by
        rw [restrictInitPerm_castSucc, restrictInitPerm_castSucc]
        exact hmax j.castSucc (Fin.castSucc_le_castSucc_iff.mpr hj)
      exact Fin.castSucc_le_castSucc_iff.mp hle
    · right
      intro j hj
      have hle : (restrictInitPerm ω hlast i).castSucc ≤ (restrictInitPerm ω hlast j).castSucc := by
        rw [restrictInitPerm_castSucc, restrictInitPerm_castSucc]
        exact hmin j.castSucc (Fin.castSucc_le_castSucc_iff.mpr hj)
      exact Fin.castSucc_le_castSucc_iff.mp hle
  · intro h k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · left
      exact (isLRMax_last_iff_apply_last ω).mpr hlast
    · rcases h i with hmax | hmin
      · left
        refine Fin.lastCases ?_ (fun j' hj ↦ ?_)
        · intro hj
          exact absurd hj (not_le_of_gt (Fin.castSucc_lt_last i))
        · rw [← restrictInitPerm_castSucc ω hlast, ← restrictInitPerm_castSucc ω hlast]
          exact Fin.castSucc_le_castSucc_iff.mpr (hmax j' (Fin.castSucc_le_castSucc_iff.mp hj))
      · right
        refine Fin.lastCases ?_ (fun j' hj ↦ ?_)
        · intro hj
          exact absurd hj (not_le_of_gt (Fin.castSucc_lt_last i))
        · rw [← restrictInitPerm_castSucc ω hlast, ← restrictInitPerm_castSucc ω hlast]
          exact Fin.castSucc_le_castSucc_iff.mpr (hmin j' (Fin.castSucc_le_castSucc_iff.mp hj))

private theorem revPerm_mul_mem_avoids132And312_iff {n : ℕ} (ω : Perm (Fin n)) :
    Fin.revPerm * ω ∈ avoids132And312 n ↔ ω ∈ avoids132And312 n := by
  simp only [mem_avoids132And312_iff, Perm.avoidsPattern_revPerm_mul_iff,
    PatternPerm.complement_perm132, PatternPerm.complement_perm312]
  exact and_comm

/-- For every $n \ge 1$, the number of permutations in $S_n$ avoiding both $132$ and $312$ is
$2^{n - 1}$. -/
theorem card_avoids132And312 {n : ℕ} (hn : 1 ≤ n) :
    (avoids132And312 n).card = 2 ^ (n - 1) := by
  rcases n with _ | m
  · omega
  clear hn
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    have huniv : avoids132And312 1 = Finset.univ := by
      ext ω
      simp only [mem_avoids132And312_iff, Finset.mem_univ, iff_true]
      exact ⟨Perm.avoidsPattern_of_lt _ (by decide), Perm.avoidsPattern_of_lt _ (by decide)⟩
    rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_one, pow_zero]
  | succ m ih =>
    let S_top := (avoids132And312 (m + 2)).filter fun ω ↦ ω (Fin.last (m + 1)) = Fin.last (m + 1)
    let S_bot := (avoids132And312 (m + 2)).filter fun ω ↦ ω (Fin.last (m + 1)) = 0
    have hunion : avoids132And312 (m + 2) = S_top ∪ S_bot := by
      ext ω
      simp only [S_top, S_bot, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      have hlr := (mem_avoids132And312_iff_lrMax_or_lrMin ω).mp h (Fin.last (m + 1))
      rcases hlr with hmax | hmin
      · exact Or.inl ⟨h, (isLRMax_last_iff_apply_last ω).mp hmax⟩
      · exact Or.inr ⟨h, (isLRMin_last_iff_apply_last ω).mp hmin⟩
    have hdisj : Disjoint S_top S_bot := by
      rw [Finset.disjoint_filter]
      intro ω _ h1 h2
      rw [h1] at h2
      have : m + 1 = 0 := congrArg Fin.val h2
      omega
    have hbot_eq : S_bot.card = S_top.card := by
      refine Finset.card_bij (fun ω _ ↦ Fin.revPerm * ω) ?_ ?_ ?_
      · intro ω hω
        simp only [S_bot, S_top, Finset.mem_filter] at hω ⊢
        refine ⟨(revPerm_mul_mem_avoids132And312_iff ω).mpr hω.1, ?_⟩
        simp [Perm.mul_apply, hω.2]
      · intro ω₁ _ ω₂ _ h
        exact mul_left_cancel h
      · intro ω' hω'
        simp only [S_top, S_bot, Finset.mem_filter] at hω' ⊢
        refine ⟨Fin.revPerm * ω', ⟨(revPerm_mul_mem_avoids132And312_iff ω').mpr hω'.1, ?_⟩, ?_⟩
        · simp [Perm.mul_apply, hω'.2]
        · ext x; simp [Perm.mul_apply]
    have htop_eq : S_top.card = (avoids132And312 (m + 1)).card := by
      refine Finset.card_bij (fun ω hω ↦ restrictInitPerm ω (Finset.mem_filter.mp hω).2) ?_ ?_ ?_
      · intro ω hω
        exact (mem_avoids132And312_of_apply_last_eq ω (Finset.mem_filter.mp hω).2).mp
          (Finset.mem_filter.mp hω).1
      · intro ω₁ hω₁ ω₂ hω₂ h
        ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · exact congrArg Fin.val
            ((Finset.mem_filter.mp hω₁).2.trans (Finset.mem_filter.mp hω₂).2.symm)
        · rw [← restrictInitPerm_castSucc ω₁ (Finset.mem_filter.mp hω₁).2,
            ← restrictInitPerm_castSucc ω₂ (Finset.mem_filter.mp hω₂).2, h]
      · intro σ hσ
        let ω : Perm (Fin (m + 2)) :=
          { toFun := Fin.lastCases (Fin.last (m + 1)) (fun i ↦ (σ i).castSucc)
            invFun := Fin.lastCases (Fin.last (m + 1)) (fun y ↦ (σ.symm y).castSucc)
            left_inv := fun k ↦ by
              refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp
            right_inv := fun y ↦ by
              refine Fin.lastCases ?_ (fun j ↦ ?_) y <;> simp }
        have hlast : ω (Fin.last (m + 1)) = Fin.last (m + 1) := by simp [ω]
        have hres : restrictInitPerm ω hlast = σ := by
          ext i
          change (ω i.castSucc).val = (σ i).val
          simp [ω]
        refine ⟨ω, Finset.mem_filter.mpr ⟨?_, hlast⟩, hres⟩
        rw [mem_avoids132And312_of_apply_last_eq ω hlast, hres]
        exact hσ
    rw [hunion, Finset.card_union_of_disjoint hdisj, hbot_eq, htop_eq, ih, pow_succ']
    ring

/-! ### Splitting and gluing permutations at the maximum entry -/

theorem card_compl_fin {m : ℕ} {S : Finset (Fin m)} {k : ℕ} (hS : S.card = k) :
    (Sᶜ).card = m - k := by
  rw [Finset.card_compl, Fintype.card_fin, hS]

/-- Embed `Fin k` monotonically into `Fin (m + 1)` via the `k`-element subset
`S : Finset (Fin m)`. -/
def leftEmb {m : ℕ} (S : Finset (Fin m)) {k : ℕ} (hS : S.card = k) (i : Fin k) :
    Fin (m + 1) :=
  (S.orderEmbOfFin hS i).castSucc

/-- Embed `Fin (m - k)` monotonically into `Fin (m + 1)` via the complement `Sᶜ`. -/
def rightEmb {m : ℕ} (S : Finset (Fin m)) {k : ℕ} (hS : S.card = k) (j : Fin (m - k)) :
    Fin (m + 1) :=
  ((Sᶜ).orderEmbOfFin (card_compl_fin hS) j).castSucc

@[simp, grind =]
theorem leftEmb_apply {m : ℕ} (S : Finset (Fin m)) {k : ℕ} (hS : S.card = k) (i : Fin k) :
    leftEmb S hS i = (S.orderEmbOfFin hS i).castSucc := rfl

@[simp, grind =]
theorem rightEmb_apply {m : ℕ} (S : Finset (Fin m)) {k : ℕ} (hS : S.card = k) (j : Fin (m - k)) :
    rightEmb S hS j = ((Sᶜ).orderEmbOfFin (card_compl_fin hS) j).castSucc := rfl

theorem strictMono_leftEmb {m : ℕ} (S : Finset (Fin m)) {k : ℕ} (hS : S.card = k) :
    StrictMono (leftEmb S hS) :=
  fun _ _ hab ↦ Fin.castSucc_lt_castSucc_iff.mpr ((S.orderEmbOfFin hS).strictMono hab)

theorem strictMono_rightEmb {m : ℕ} (S : Finset (Fin m)) {k : ℕ} (hS : S.card = k) :
    StrictMono (rightEmb S hS) :=
  fun _ _ hab ↦
    Fin.castSucc_lt_castSucc_iff.mpr (((Sᶜ).orderEmbOfFin (card_compl_fin hS)).strictMono hab)

private theorem leftEmb_lt_last {m : ℕ} (S : Finset (Fin m)) {k : ℕ} (hS : S.card = k) (i : Fin k) :
    leftEmb S hS i < Fin.last m :=
  Fin.castSucc_lt_last _

private theorem rightEmb_lt_last {m : ℕ} (S : Finset (Fin m)) {k : ℕ} (hS : S.card = k)
    (j : Fin (m - k)) : rightEmb S hS j < Fin.last m :=
  Fin.castSucc_lt_last _

/-- Forward map for `gluePerm`. -/
def gluePermFun {m : ℕ} (pos : Fin (m + 1)) {S : Finset (Fin m)} (hS : S.card = pos.val)
    (ℓ : Perm (Fin pos.val)) (r : Perm (Fin (m - pos.val))) (x : Fin (m + 1)) : Fin (m + 1) :=
  if h1 : x.val < pos.val then
    leftEmb S hS (ℓ ⟨x.val, h1⟩)
  else if h2 : x.val = pos.val then
    Fin.last m
  else
    rightEmb S hS (r ⟨x.val - (pos.val + 1), by have := x.isLt; omega⟩)

/-- Inverse map for `gluePerm`. -/
def gluePermInv {m : ℕ} (pos : Fin (m + 1)) {S : Finset (Fin m)} (hS : S.card = pos.val)
    (ℓ : Perm (Fin pos.val)) (r : Perm (Fin (m - pos.val))) (y : Fin (m + 1)) : Fin (m + 1) :=
  if hy : y.val < m then
    let y' : Fin m := ⟨y.val, hy⟩
    if hyS : y' ∈ S then
      ⟨(ℓ.symm ((S.orderIsoOfFin hS).symm ⟨y', hyS⟩)).val, by
        have := (ℓ.symm ((S.orderIsoOfFin hS).symm ⟨y', hyS⟩)).isLt
        have := pos.isLt
        omega⟩
    else
      have hySc : y' ∈ Sᶜ := Finset.mem_compl.mpr hyS
      ⟨pos.val + 1 + (r.symm (((Sᶜ).orderIsoOfFin (card_compl_fin hS)).symm ⟨y', hySc⟩)).val, by
        have := (r.symm (((Sᶜ).orderIsoOfFin (card_compl_fin hS)).symm ⟨y', hySc⟩)).isLt
        have := pos.isLt
        omega⟩
  else
    pos

/-- Glue a left permutation `ℓ : Perm (Fin pos.val)` (mapped order-preservingly onto `S`) and a
right permutation `r : Perm (Fin (m - pos.val))` (mapped order-preservingly onto `Sᶜ`) around
the global maximum `Fin.last m` placed at position `pos`. -/
def gluePerm {m : ℕ} (pos : Fin (m + 1)) {S : Finset (Fin m)} (hS : S.card = pos.val)
    (ℓ : Perm (Fin pos.val)) (r : Perm (Fin (m - pos.val))) : Perm (Fin (m + 1)) where
  toFun := gluePermFun pos hS ℓ r
  invFun := gluePermInv pos hS ℓ r
  left_inv x := by
    dsimp only [gluePermFun]
    by_cases h1 : x.val < pos.val
    · rw [dite_eq_left h1]
      set a := ℓ ⟨x.val, h1⟩
      have hy_lt : (leftEmb S hS a).val < m := (S.orderEmbOfFin hS a).isLt
      have hy_mem : (⟨(leftEmb S hS a).val, hy_lt⟩ : Fin m) ∈ S := S.orderEmbOfFin_mem hS a
      dsimp only [gluePermInv]
      rw [dite_eq_left hy_lt, dite_eq_left hy_mem]
      apply Fin.ext
      dsimp only
      have hsub : (⟨⟨(leftEmb S hS a).val, hy_lt⟩, hy_mem⟩ : S) = S.orderIsoOfFin hS a :=
        Subtype.ext (Finset.coe_orderIsoOfFin_apply S hS a).symm
      rw [hsub, OrderIso.symm_apply_apply]
      change (ℓ.symm (ℓ ⟨x.val, h1⟩)).val = x.val
      rw [Equiv.symm_apply_apply]
    · rw [dite_eq_right h1]
      by_cases h2 : x.val = pos.val
      · rw [dite_eq_left h2]
        dsimp only [gluePermInv]
        rw [dite_eq_right (by simp)]
        exact Fin.ext h2.symm
      · rw [dite_eq_right h2]
        set b := r ⟨x.val - (pos.val + 1), by have := x.isLt; omega⟩
        have hy_lt : (rightEmb S hS b).val < m :=
          ((Sᶜ).orderEmbOfFin (card_compl_fin hS) b).isLt
        have hy_nmem : ¬ (⟨(rightEmb S hS b).val, hy_lt⟩ : Fin m) ∈ S :=
          Finset.mem_compl.mp ((Sᶜ).orderEmbOfFin_mem (card_compl_fin hS) b)
        dsimp only [gluePermInv]
        rw [dite_eq_left hy_lt, dite_eq_right hy_nmem]
        apply Fin.ext
        dsimp only
        have hsub :
            (⟨⟨(rightEmb S hS b).val, hy_lt⟩, Finset.mem_compl.mpr hy_nmem⟩ :
              (Sᶜ : Finset (Fin m))) = (Sᶜ).orderIsoOfFin (card_compl_fin hS) b :=
          Subtype.ext (Finset.coe_orderIsoOfFin_apply (Sᶜ) (card_compl_fin hS) b).symm
        rw [hsub, OrderIso.symm_apply_apply]
        change pos.val + 1 + (r.symm (r ⟨x.val - (pos.val + 1), _⟩)).val = x.val
        rw [Equiv.symm_apply_apply]
        dsimp only
        omega
  right_inv y := by
    dsimp only [gluePermInv]
    by_cases hy : y.val < m
    · rw [dite_eq_left hy]
      by_cases hyS : (⟨y.val, hy⟩ : Fin m) ∈ S
      · rw [dite_eq_left hyS]
        set a := ℓ.symm ((S.orderIsoOfFin hS).symm ⟨⟨y.val, hy⟩, hyS⟩)
        dsimp only [gluePermFun]
        rw [dite_eq_left a.isLt]
        have ha : (⟨a.val, a.isLt⟩ : Fin pos.val) = a := Fin.ext rfl
        rw [ha]
        dsimp only [a]
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        change (S.orderEmbOfFin hS ((S.orderIsoOfFin hS).symm ⟨⟨y.val, hy⟩, hyS⟩)).val = y.val
        rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      · rw [dite_eq_right hyS]
        set b := r.symm (((Sᶜ).orderIsoOfFin (card_compl_fin hS)).symm
          ⟨⟨y.val, hy⟩, Finset.mem_compl.mpr hyS⟩)
        dsimp only [gluePermFun]
        have hgt1 : ¬ pos.val + 1 + b.val < pos.val := by omega
        have hgt2 : ¬ pos.val + 1 + b.val = pos.val := by omega
        rw [dite_eq_right hgt1, dite_eq_right hgt2]
        have hb : (⟨pos.val + 1 + b.val - (pos.val + 1), by have := b.isLt; omega⟩ :
            Fin (m - pos.val)) = b := Fin.ext (by dsimp only; omega)
        rw [hb]
        dsimp only [b]
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        change ((Sᶜ).orderEmbOfFin (card_compl_fin hS)
          (((Sᶜ).orderIsoOfFin (card_compl_fin hS)).symm
            ⟨⟨y.val, hy⟩, Finset.mem_compl.mpr hyS⟩)).val = y.val
        rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    · rw [dite_eq_right hy]
      dsimp only [gluePermFun]
      rw [dite_eq_right (lt_irrefl _), dite_eq_left rfl]
      apply Fin.ext
      have := y.isLt
      simp; omega

theorem gluePerm_apply_self {m : ℕ} (pos : Fin (m + 1)) {S : Finset (Fin m)}
    (hS : S.card = pos.val) (ℓ : Perm (Fin pos.val)) (r : Perm (Fin (m - pos.val))) :
    gluePerm pos hS ℓ r pos = Fin.last m := by
  change gluePermFun pos hS ℓ r pos = Fin.last m
  dsimp only [gluePermFun]
  rw [dite_eq_right (lt_irrefl _), dite_eq_left rfl]

theorem gluePerm_symm_last {m : ℕ} (pos : Fin (m + 1)) {S : Finset (Fin m)}
    (hS : S.card = pos.val) (ℓ : Perm (Fin pos.val)) (r : Perm (Fin (m - pos.val))) :
    (gluePerm pos hS ℓ r).symm (Fin.last m) = pos :=
  (Equiv.symm_apply_eq _).mpr (gluePerm_apply_self pos hS ℓ r).symm

theorem gluePerm_apply_lt {m : ℕ} (pos : Fin (m + 1)) {S : Finset (Fin m)}
    (hS : S.card = pos.val) (ℓ : Perm (Fin pos.val)) (r : Perm (Fin (m - pos.val)))
    {x : Fin (m + 1)} (hx : x.val < pos.val) :
    gluePerm pos hS ℓ r x = leftEmb S hS (ℓ ⟨x.val, hx⟩) := by
  change gluePermFun pos hS ℓ r x = _
  dsimp only [gluePermFun]
  rw [dite_eq_left hx]

theorem gluePerm_apply_gt {m : ℕ} (pos : Fin (m + 1)) {S : Finset (Fin m)}
    (hS : S.card = pos.val) (ℓ : Perm (Fin pos.val)) (r : Perm (Fin (m - pos.val)))
    {x : Fin (m + 1)} (hx : pos.val < x.val) :
    gluePerm pos hS ℓ r x =
      rightEmb S hS (r ⟨x.val - (pos.val + 1), by have := x.isLt; omega⟩) := by
  change gluePermFun pos hS ℓ r x = _
  dsimp only [gluePermFun]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

theorem ofFn_gluePerm {m : ℕ} (pos : Fin (m + 1)) {S : Finset (Fin m)}
    (hS : S.card = pos.val) (ℓ : Perm (Fin pos.val)) (r : Perm (Fin (m - pos.val))) :
    List.ofFn (gluePerm pos hS ℓ r) =
      (List.ofFn ℓ).map (leftEmb S hS) ++
        Fin.last m :: (List.ofFn r).map (rightEmb S hS) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    rw [List.getElem_ofFn]
    by_cases h1 : i < pos.val
    · rw [List.getElem_append_left (by simp [h1]), List.getElem_map, List.getElem_ofFn]
      exact gluePerm_apply_lt pos hS ℓ r (x := ⟨i, hi1⟩) h1
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_ofFn]
      by_cases h2 : i = pos.val
      · have hsub : i - pos.val = 0 := by omega
        simp only [hsub, List.getElem_cons_zero]
        have hpos : (⟨i, hi1⟩ : Fin (m + 1)) = pos := Fin.ext h2
        rw [hpos, gluePerm_apply_self]
      · obtain ⟨d, hd⟩ : ∃ d, i - pos.val = d + 1 := ⟨i - (pos.val + 1), by omega⟩
        simp only [hd, List.getElem_cons_succ, List.getElem_map, List.getElem_ofFn]
        rw [gluePerm_apply_gt pos hS ℓ r (x := ⟨i, hi1⟩) (by dsimp; omega)]
        congr 2
        apply Fin.ext
        dsimp only
        omega

private lemma ofFn_stackSort {n : ℕ} (p : Perm (Fin n)) :
    List.ofFn p.stackSort = (List.ofFn p).stackSort := by
  simp only [List.ofFn_eq_map, Perm.map_finRange_stackSort]

private lemma stackSort_append_strictMax_append {α : Type*} [LinearOrder α]
    (L R : List α) (m : α) (hL : ∀ x ∈ L, x < m) (hR : ∀ x ∈ R, x < m) :
    (L ++ m :: R).stackSort = L.stackSort ++ R.stackSort ++ [m] :=
  List.stackSort_append_max_append L R m hL (fun x hx ↦ (hR x hx).le)

private lemma stackSort_map_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β] :
    ∀ (l : List α) {f : α → β}, StrictMono f → (l.map f).stackSort = l.stackSort.map f
  | [], _, _ => rfl
  | a :: t, f, hf => by
    obtain ⟨L, m, R, h⟩ := List.splitMax_ne_nil (List.cons_ne_nil a t)
    have hcat : L ++ m :: R = a :: t := List.splitMax_append_eq h
    have hL : ∀ x ∈ L, x < m := fun _ hx ↦ List.splitMax_left_lt h hx
    have hR : ∀ x ∈ R, x ≤ m := fun _ hx ↦ List.splitMax_right_le h hx
    have hLlen : L.length < (a :: t).length := List.splitMax_left_length_lt h
    have hRlen : R.length < (a :: t).length := List.splitMax_right_length_lt h
    have hmap_cat : (a :: t).map f = L.map f ++ f m :: R.map f := by
      rw [← hcat, List.map_append, List.map_cons]
    have hLf : ∀ y ∈ L.map f, y < f m := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hf (hL x hx)
    have hRf : ∀ y ∈ R.map f, y ≤ f m := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hf.monotone (hR x hx)
    rw [hmap_cat, List.stackSort_append_max_append (L.map f) (R.map f) (f m) hLf hRf,
      stackSort_map_strictMono L hf, stackSort_map_strictMono R hf,
      ← hcat, List.stackSort_append_max_append L R m hL hR,
      List.map_append, List.map_append, List.map_singleton]
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_cons] at hLlen hRlen; omega

theorem ofFn_gluePerm_stackSort {m : ℕ} (pos : Fin (m + 1)) {S : Finset (Fin m)}
    (hS : S.card = pos.val) (ℓ : Perm (Fin pos.val)) (r : Perm (Fin (m - pos.val))) :
    List.ofFn (gluePerm pos hS ℓ r).stackSort =
      (List.ofFn ℓ.stackSort).map (leftEmb S hS) ++
        (List.ofFn r.stackSort).map (rightEmb S hS) ++ [Fin.last m] := by
  rw [ofFn_stackSort, ofFn_gluePerm]
  have hL : ∀ x ∈ (List.ofFn ℓ).map (leftEmb S hS), x < Fin.last m := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact leftEmb_lt_last S hS i
  have hR : ∀ x ∈ (List.ofFn r).map (rightEmb S hS), x < Fin.last m := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact rightEmb_lt_last S hS j
  rw [stackSort_append_strictMax_append _ _ _ hL hR,
    stackSort_map_strictMono _ (strictMono_leftEmb S hS),
    stackSort_map_strictMono _ (strictMono_rightEmb S hS),
    ← ofFn_stackSort, ← ofFn_stackSort]

theorem gluePerm_stackSort_apply_lt {m : ℕ} (pos : Fin (m + 1)) {S : Finset (Fin m)}
    (hS : S.card = pos.val) (ℓ : Perm (Fin pos.val)) (r : Perm (Fin (m - pos.val)))
    {k : Fin (m + 1)} (hk : k.val < pos.val) :
    (gluePerm pos hS ℓ r).stackSort k = leftEmb S hS (ℓ.stackSort ⟨k.val, hk⟩) := by
  have hk_lt : k.val < ((List.ofFn ℓ.stackSort).map (leftEmb S hS) ++
      (List.ofFn r.stackSort).map (rightEmb S hS) ++ [Fin.last m]).length := by
    have := pos.isLt; simp; omega
  have hget : (List.ofFn (gluePerm pos hS ℓ r).stackSort)[k.val]'(by
      simp only [List.length_ofFn]; exact k.isLt) =
      ((List.ofFn ℓ.stackSort).map (leftEmb S hS) ++
        (List.ofFn r.stackSort).map (rightEmb S hS) ++ [Fin.last m])[k.val]'hk_lt := by
    simp only [ofFn_gluePerm_stackSort]
  simp only [List.getElem_ofFn, List.append_assoc, List.getElem_append_left, List.length_map,
    List.length_ofFn, hk, List.getElem_map] at hget
  exact hget

theorem gluePerm_stackSort_apply_mid {m : ℕ} (pos : Fin (m + 1)) {S : Finset (Fin m)}
    (hS : S.card = pos.val) (ℓ : Perm (Fin pos.val)) (r : Perm (Fin (m - pos.val)))
    {k : Fin (m + 1)} (hk1 : pos.val ≤ k.val) (hk2 : k.val < m) :
    (gluePerm pos hS ℓ r).stackSort k =
      rightEmb S hS (r.stackSort ⟨k.val - pos.val, by omega⟩) := by
  have hk_lt : k.val < ((List.ofFn ℓ.stackSort).map (leftEmb S hS) ++
      (List.ofFn r.stackSort).map (rightEmb S hS) ++ [Fin.last m]).length := by
    have := pos.isLt; simp; omega
  have hget : (List.ofFn (gluePerm pos hS ℓ r).stackSort)[k.val]'(by
      simp only [List.length_ofFn]; exact k.isLt) =
      ((List.ofFn ℓ.stackSort).map (leftEmb S hS) ++
        (List.ofFn r.stackSort).map (rightEmb S hS) ++ [Fin.last m])[k.val]'hk_lt := by
    simp only [ofFn_gluePerm_stackSort]
  have hsublt : k.val - pos.val < m - pos.val := by omega
  simp only [List.getElem_ofFn, List.append_assoc] at hget
  rw [List.getElem_append_right (by simp only [List.length_map, List.length_ofFn]; exact hk1)]
    at hget
  simp only [List.length_map, List.length_ofFn, List.getElem_append_left, hsublt,
    List.getElem_map, List.getElem_ofFn] at hget
  exact hget

theorem gluePerm_stackSort_apply_last {m : ℕ} (pos : Fin (m + 1)) {S : Finset (Fin m)}
    (hS : S.card = pos.val) (ℓ : Perm (Fin pos.val)) (r : Perm (Fin (m - pos.val))) :
    (gluePerm pos hS ℓ r).stackSort (Fin.last m) = Fin.last m := by
  have hm_lt : m < ((List.ofFn ℓ.stackSort).map (leftEmb S hS) ++
      (List.ofFn r.stackSort).map (rightEmb S hS) ++ [Fin.last m]).length := by
    have := pos.isLt; simp; omega
  have hget : (List.ofFn (gluePerm pos hS ℓ r).stackSort)[m]'(by simp) =
      ((List.ofFn ℓ.stackSort).map (leftEmb S hS) ++
        (List.ofFn r.stackSort).map (rightEmb S hS) ++ [Fin.last m])[m]'hm_lt := by
    simp only [ofFn_gluePerm_stackSort]
  rw [List.getElem_ofFn, List.getElem_append_right (by simp; omega)] at hget
  simp only [List.length_append, List.length_map, List.length_ofFn] at hget
  have hsub : m - (pos.val + (m - pos.val)) = 0 := by omega
  simp only [hsub, List.getElem_singleton] at hget
  exact hget

/-- Any entry away from `pos` in a permutation mapping `pos` to `Fin.last m` has value `< m`. -/
theorem val_lt_of_ne_last {m : ℕ} {p : Perm (Fin (m + 1))} {pos : Fin (m + 1)}
    (hpos : p pos = Fin.last m) {idx : Fin (m + 1)} (hne : idx ≠ pos) :
    (p idx).val < m := by
  have hpne : p idx ≠ Fin.last m := hpos ▸ p.injective.ne hne
  have hlt := (p idx).isLt
  have hvne : (p idx).val ≠ m := fun h ↦ hpne (Fin.ext h)
  omega

/-- The set of values in `Fin m` appearing to the left of `pos` in a permutation
`p : Perm (Fin (m + 1))` satisfying `p pos = Fin.last m`. -/
def leftValueSet {m : ℕ} (p : Perm (Fin (m + 1))) (pos : Fin (m + 1))
    (hpos : p pos = Fin.last m) : Finset (Fin m) :=
  Finset.univ.image fun i : Fin pos.val ↦
    let idx : Fin (m + 1) := ⟨i.val, by have := pos.isLt; omega⟩
    have hne : idx ≠ pos := Fin.ne_of_val_ne (by dsimp [idx]; omega)
    ⟨(p idx).val, val_lt_of_ne_last hpos hne⟩

theorem card_leftValueSet {m : ℕ} (p : Perm (Fin (m + 1))) (pos : Fin (m + 1))
    (hpos : p pos = Fin.last m) : (leftValueSet p pos hpos).card = pos.val := by
  rw [leftValueSet, Finset.card_image_of_injective]
  · simp
  · intro i₁ i₂ heq
    dsimp only at heq
    have h1 : (p ⟨i₁.val, by have := pos.isLt; omega⟩).val =
        (p ⟨i₂.val, by have := pos.isLt; omega⟩).val :=
      congrArg (fun z : Fin m ↦ z.val) heq
    have h2 : (⟨i₁.val, by have := pos.isLt; omega⟩ : Fin (m + 1)) =
        ⟨i₂.val, by have := pos.isLt; omega⟩ := p.injective (Fin.ext h1)
    exact Fin.ext (congrArg (fun z : Fin (m + 1) ↦ z.val) h2)

private theorem mem_leftValueSet_iff {m : ℕ} (p : Perm (Fin (m + 1))) (pos : Fin (m + 1))
    (hpos : p pos = Fin.last m) (y : Fin m) :
    y ∈ leftValueSet p pos hpos ↔
      ∃ i : Fin pos.val, p ⟨i.val, by have := pos.isLt; omega⟩ = y.castSucc := by
  simp only [leftValueSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, Fin.ext rfl⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, Fin.ext ?_⟩
    exact (congrArg Fin.val hi).trans (Fin.val_castSucc y)

/-- Standardization of the prefix of `p` strictly before `pos` as a permutation in
`Perm (Fin pos.val)`. -/
noncomputable def leftStandardize {m : ℕ} (p : Perm (Fin (m + 1))) (pos : Fin (m + 1))
    (hpos : p pos = Fin.last m) : Perm (Fin pos.val) :=
  let S := leftValueSet p pos hpos
  let hS := card_leftValueSet p pos hpos
  let f : Fin pos.val → Fin pos.val := fun i ↦
    let idx : Fin (m + 1) := ⟨i.val, by have := pos.isLt; omega⟩
    have hne : idx ≠ pos := Fin.ne_of_val_ne (by dsimp [idx]; omega)
    have hi : ⟨(p idx).val, val_lt_of_ne_last hpos hne⟩ ∈ S :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    (S.orderIsoOfFin hS).symm ⟨_, hi⟩
  have hf : Function.Injective f := by
    intro i₁ i₂ heq
    have h1 := congrArg (S.orderIsoOfFin hS) heq
    simp only [f, OrderIso.apply_symm_apply] at h1
    have h1' : (p ⟨i₁.val, by have := pos.isLt; omega⟩).val =
        (p ⟨i₂.val, by have := pos.isLt; omega⟩).val :=
      congrArg (fun z : S ↦ z.1.val) h1
    have h2 : (⟨i₁.val, by have := pos.isLt; omega⟩ : Fin (m + 1)) =
        ⟨i₂.val, by have := pos.isLt; omega⟩ := p.injective (Fin.ext h1')
    exact Fin.ext (congrArg (fun z : Fin (m + 1) ↦ z.val) h2)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)

/-- Standardization of the suffix of `p` strictly after `pos` as a permutation in
`Perm (Fin (m - pos.val))`. -/
noncomputable def rightStandardize {m : ℕ} (p : Perm (Fin (m + 1))) (pos : Fin (m + 1))
    (hpos : p pos = Fin.last m) : Perm (Fin (m - pos.val)) :=
  let S := leftValueSet p pos hpos
  let hSc := card_compl_fin (card_leftValueSet p pos hpos)
  let f : Fin (m - pos.val) → Fin (m - pos.val) := fun j ↦
    let idx : Fin (m + 1) := ⟨pos.val + 1 + j.val, by have := pos.isLt; omega⟩
    have hne : idx ≠ pos := Fin.ne_of_val_ne (by dsimp [idx]; omega)
    have hj : ⟨(p idx).val, val_lt_of_ne_last hpos hne⟩ ∈ Sᶜ := by
      rw [Finset.mem_compl, mem_leftValueSet_iff]
      rintro ⟨i, hi⟩
      have hp_eq : p idx = p ⟨i.val, by have := pos.isLt; omega⟩ :=
        (Fin.ext rfl).trans hi.symm
      have heq : idx = ⟨i.val, by have := pos.isLt; omega⟩ := p.injective hp_eq
      have : pos.val + 1 + j.val = i.val := congrArg Fin.val heq
      omega
    ((Sᶜ).orderIsoOfFin hSc).symm ⟨_, hj⟩
  have hf : Function.Injective f := by
    intro j₁ j₂ heq
    have h1 := congrArg ((Sᶜ).orderIsoOfFin hSc) heq
    simp only [f, OrderIso.apply_symm_apply] at h1
    have h1' : (p ⟨pos.val + 1 + j₁.val, by have := pos.isLt; omega⟩).val =
        (p ⟨pos.val + 1 + j₂.val, by have := pos.isLt; omega⟩).val :=
      congrArg (fun z : (Sᶜ : Finset (Fin m)) ↦ z.1.val) h1
    have h2 : (⟨pos.val + 1 + j₁.val, by have := pos.isLt; omega⟩ : Fin (m + 1)) =
        ⟨pos.val + 1 + j₂.val, by have := pos.isLt; omega⟩ := p.injective (Fin.ext h1')
    have : pos.val + 1 + j₁.val = pos.val + 1 + j₂.val := congrArg Fin.val h2
    exact Fin.ext (by omega)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)

private theorem leftStandardize_apply {m : ℕ} (p : Perm (Fin (m + 1))) (pos : Fin (m + 1))
    (hpos : p pos = Fin.last m) (i : Fin pos.val) :
    leftEmb (leftValueSet p pos hpos) (card_leftValueSet p pos hpos)
      (leftStandardize p pos hpos i) = p ⟨i.val, by have := pos.isLt; omega⟩ := by
  apply Fin.ext
  change ((leftValueSet p pos hpos).orderEmbOfFin _ ((leftStandardize p pos hpos) i)).val =
    (p ⟨i.val, _⟩).val
  dsimp [leftStandardize, Equiv.ofBijective_apply]
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

private theorem rightStandardize_apply {m : ℕ} (p : Perm (Fin (m + 1))) (pos : Fin (m + 1))
    (hpos : p pos = Fin.last m) (j : Fin (m - pos.val)) :
    rightEmb (leftValueSet p pos hpos) (card_leftValueSet p pos hpos)
      (rightStandardize p pos hpos j) = p ⟨pos.val + 1 + j.val, by have := pos.isLt; omega⟩ := by
  apply Fin.ext
  change (((leftValueSet p pos hpos)ᶜ).orderEmbOfFin _ ((rightStandardize p pos hpos) j)).val =
    (p ⟨pos.val + 1 + j.val, _⟩).val
  dsimp [rightStandardize, Equiv.ofBijective_apply]
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

theorem gluePerm_leftStandardize_rightStandardize {m : ℕ} (p : Perm (Fin (m + 1)))
    (pos : Fin (m + 1)) (hpos : p pos = Fin.last m) :
    gluePerm pos (card_leftValueSet p pos hpos)
      (leftStandardize p pos hpos) (rightStandardize p pos hpos) = p := by
  ext x
  by_cases h1 : x.val < pos.val
  · rw [gluePerm_apply_lt _ _ _ _ h1, leftStandardize_apply]
  · by_cases h2 : x.val = pos.val
    · have hxp : x = pos := Fin.ext h2
      subst hxp
      rw [gluePerm_apply_self, hpos]
    · have hgt : pos.val < x.val := by omega
      rw [gluePerm_apply_gt _ _ _ _ hgt, rightStandardize_apply]
      exact congrArg (fun z : Fin (m + 1) ↦ (p z).val) (Fin.ext (by dsimp only; omega))

theorem leftValueSet_gluePerm {m : ℕ} (pos : Fin (m + 1)) {S : Finset (Fin m)}
    (hS : S.card = pos.val) (ℓ : Perm (Fin pos.val)) (r : Perm (Fin (m - pos.val))) :
    leftValueSet (gluePerm pos hS ℓ r) pos (gluePerm_apply_self pos hS ℓ r) = S := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rw [mem_leftValueSet_iff] at hy
    obtain ⟨i, hi⟩ := hy
    rw [gluePerm_apply_lt pos hS ℓ r (x := ⟨i.val, _⟩) i.isLt] at hi
    have hi' : (⟨i.val, i.isLt⟩ : Fin pos.val) = i := Fin.ext rfl
    rw [hi'] at hi
    have hy_eq : y = S.orderEmbOfFin hS (ℓ i) := Fin.castSucc_inj.mp hi.symm
    rw [hy_eq]
    exact S.orderEmbOfFin_mem hS (ℓ i)
  · rw [card_leftValueSet, hS]

theorem leftStandardize_gluePerm {m : ℕ} (pos : Fin (m + 1)) {S : Finset (Fin m)}
    (hS : S.card = pos.val) (ℓ : Perm (Fin pos.val)) (r : Perm (Fin (m - pos.val))) :
    leftStandardize (gluePerm pos hS ℓ r) pos (gluePerm_apply_self pos hS ℓ r) = ℓ := by
  set p := gluePerm pos hS ℓ r
  have hp : p pos = Fin.last m := gluePerm_apply_self pos hS ℓ r
  have hset : leftValueSet p pos hp = S := leftValueSet_gluePerm pos hS ℓ r
  apply Equiv.ext
  intro i
  have h1 := leftStandardize_apply p pos hp i
  rw [gluePerm_apply_lt pos hS ℓ r (x := ⟨i.val, _⟩) i.isLt] at h1
  have hi' : (⟨i.val, i.isLt⟩ : Fin pos.val) = i := Fin.ext rfl
  rw [hi'] at h1
  have h2 : leftEmb S hS (leftStandardize p pos hp i) = leftEmb S hS (ℓ i) := by
    calc leftEmb S hS (leftStandardize p pos hp i)
      _ = leftEmb (leftValueSet p pos hp) (card_leftValueSet p pos hp)
            (leftStandardize p pos hp i) := by simp only [hset]
      _ = leftEmb S hS (ℓ i) := h1
  exact (strictMono_leftEmb S hS).injective h2

theorem rightStandardize_gluePerm {m : ℕ} (pos : Fin (m + 1)) {S : Finset (Fin m)}
    (hS : S.card = pos.val) (ℓ : Perm (Fin pos.val)) (r : Perm (Fin (m - pos.val))) :
    rightStandardize (gluePerm pos hS ℓ r) pos (gluePerm_apply_self pos hS ℓ r) = r := by
  set p := gluePerm pos hS ℓ r
  have hp : p pos = Fin.last m := gluePerm_apply_self pos hS ℓ r
  have hset : leftValueSet p pos hp = S := leftValueSet_gluePerm pos hS ℓ r
  apply Equiv.ext
  intro j
  have h1 := rightStandardize_apply p pos hp j
  rw [gluePerm_apply_gt pos hS ℓ r (x := ⟨pos.val + 1 + j.val, _⟩) (by dsimp; omega)] at h1
  have hsub : (⟨pos.val + 1 + j.val - (pos.val + 1), by have := j.isLt; omega⟩ :
      Fin (m - pos.val)) = j := Fin.ext (by dsimp; omega)
  rw [hsub] at h1
  have h2 : rightEmb S hS (rightStandardize p pos hp j) = rightEmb S hS (r j) := by
    calc rightEmb S hS (rightStandardize p pos hp j)
      _ = rightEmb (leftValueSet p pos hp) (card_leftValueSet p pos hp)
            (rightStandardize p pos hp j) := by simp only [hset]
      _ = rightEmb S hS (r j) := h1
  exact (strictMono_rightEmb S hS).injective h2

/-! ### The two admissible left value sets $S_{\min}(x_0)$ and $S_{\max}(x_0)$ -/

/-- The value set $S_{\min}(x_0) = \{s \in \{0, \dots, m - 1\} : x_0 < s \le x_0 + i - 1\}$
for the left block $L$ when the leftmost entry of $s(R)$ acts as a left-to-right minimum. -/
def lrMinValueSet {m : ℕ} (pos : Fin (m + 1)) (x₀ : Fin (m - pos.val)) : Finset (Fin m) :=
  Finset.univ.filter fun s : Fin m ↦ x₀.val < s.val ∧ s.val ≤ x₀.val + pos.val

/-- The value set $S_{\max}(x_0) = \{s \in \{0, \dots, m - 1\} : x_0 \le s < x_0 + i - 1\}$
for the left block $L$ when the leftmost entry of $s(R)$ acts as a left-to-right maximum. -/
def lrMaxValueSet {m : ℕ} (pos : Fin (m + 1)) (x₀ : Fin (m - pos.val)) : Finset (Fin m) :=
  Finset.univ.filter fun s : Fin m ↦ x₀.val ≤ s.val ∧ s.val < x₀.val + pos.val

@[simp, grind =]
theorem mem_lrMinValueSet_iff {m : ℕ} (pos : Fin (m + 1)) (x₀ : Fin (m - pos.val)) (s : Fin m) :
    s ∈ lrMinValueSet pos x₀ ↔ x₀.val < s.val ∧ s.val ≤ x₀.val + pos.val := by
  simp [lrMinValueSet]

@[simp, grind =]
theorem mem_lrMaxValueSet_iff {m : ℕ} (pos : Fin (m + 1)) (x₀ : Fin (m - pos.val)) (s : Fin m) :
    s ∈ lrMaxValueSet pos x₀ ↔ x₀.val ≤ s.val ∧ s.val < x₀.val + pos.val := by
  simp [lrMaxValueSet]

theorem card_lrMinValueSet {m : ℕ} (pos : Fin (m + 1)) (x₀ : Fin (m - pos.val)) :
    (lrMinValueSet pos x₀).card = pos.val := by
  have heq : lrMinValueSet pos x₀ =
      Finset.univ.image fun i : Fin pos.val ↦
        (⟨x₀.val + 1 + i.val, by have := x₀.isLt; omega⟩ : Fin m) := by
    ext s
    simp only [lrMinValueSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨s.val - (x₀.val + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨i, rfl⟩
      dsimp; omega
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro i₁ i₂ h
    have : x₀.val + 1 + i₁.val = x₀.val + 1 + i₂.val := congrArg Fin.val h
    exact Fin.ext (by omega)

theorem card_lrMaxValueSet {m : ℕ} (pos : Fin (m + 1)) (x₀ : Fin (m - pos.val)) :
    (lrMaxValueSet pos x₀).card = pos.val := by
  have heq : lrMaxValueSet pos x₀ =
      Finset.univ.image fun i : Fin pos.val ↦
        (⟨x₀.val + i.val, by have := x₀.isLt; omega⟩ : Fin m) := by
    ext s
    simp only [lrMaxValueSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨s.val - x₀.val, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨i, rfl⟩
      dsimp; omega
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro i₁ i₂ h
    have : x₀.val + i₁.val = x₀.val + i₂.val := congrArg Fin.val h
    exact Fin.ext (by omega)

theorem lrMinValueSet_ne_lrMaxValueSet {m : ℕ} {pos : Fin (m + 1)} (hpos0 : 0 < pos.val)
    (x₀ : Fin (m - pos.val)) : lrMinValueSet pos x₀ ≠ lrMaxValueSet pos x₀ := by
  intro heq
  let s₀ : Fin m := ⟨x₀.val, by have := x₀.isLt; omega⟩
  have hmem : s₀ ∈ lrMaxValueSet pos x₀ := by
    simp [lrMaxValueSet, s₀, hpos0]
  rw [← heq] at hmem
  simp [lrMinValueSet, s₀] at hmem

/-- Any strictly monotone map `Fin k → Fin m` whose range lies in a `k`-element subset `T`
coincides with `T.orderEmbOfFin hT`. -/
theorem orderEmbOfFin_eq_of_strictMono {m k : ℕ} {T : Finset (Fin m)} (hT : T.card = k)
    {f : Fin k → Fin m} (hf_mono : StrictMono f) (hf_mem : ∀ a : Fin k, f a ∈ T) :
    (T.orderEmbOfFin hT : Fin k → Fin m) = f := by
  have himg : Finset.univ.image f = T := by
    refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
      exact hf_mem a
    · rw [Finset.card_image_of_injective _ hf_mono.injective, Finset.card_univ,
        Fintype.card_fin, hT]
  ext a : 1
  rcases a with ⟨v, hv⟩
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    let a : Fin k := ⟨v, hv⟩
    have hfa_in : f a ∈ Finset.univ.image (T.orderEmbOfFin hT) := by
      rw [Finset.image_orderEmbOfFin_univ, ← himg]
      exact Finset.mem_image_of_mem f (Finset.mem_univ a)
    obtain ⟨b, _, hfb⟩ := Finset.mem_image.mp hfa_in
    have hga_in : T.orderEmbOfFin hT a ∈ Finset.univ.image f := by
      rw [himg]
      exact T.orderEmbOfFin_mem hT a
    obtain ⟨c, _, hgc⟩ := Finset.mem_image.mp hga_in
    have hba : a ≤ b := by
      by_contra hlt
      have hba_lt : b < a := not_le.mp hlt
      have heq : T.orderEmbOfFin hT b = f b := ih b.val hba_lt b.isLt
      have hlt1 : f b < f a := hf_mono hba_lt
      rw [← heq, hfb] at hlt1
      exact lt_irrefl _ hlt1
    have hca : a ≤ c := by
      by_contra hlt
      have hca_lt : c < a := not_le.mp hlt
      have heq : T.orderEmbOfFin hT c = f c := ih c.val hca_lt c.isLt
      have hlt1 : T.orderEmbOfFin hT c < T.orderEmbOfFin hT a :=
        (T.orderEmbOfFin hT).strictMono hca_lt
      rw [heq, hgc] at hlt1
      exact lt_irrefl _ hlt1
    exact le_antisymm (hfb ▸ (T.orderEmbOfFin hT).monotone hba) (hgc ▸ hf_mono.monotone hca)

theorem lrMinValueSet_compl_orderEmbOfFin {m : ℕ} (pos : Fin (m + 1))
    (x₀ : Fin (m - pos.val)) (a : Fin (m - pos.val)) :
    (((lrMinValueSet pos x₀)ᶜ).orderEmbOfFin
      (card_compl_fin (card_lrMinValueSet pos x₀)) a).val =
      if a.val ≤ x₀.val then a.val else a.val + pos.val := by
  let f : Fin (m - pos.val) → Fin m := fun b ↦
    if hb : b.val ≤ x₀.val then ⟨b.val, by have := x₀.isLt; omega⟩
    else ⟨b.val + pos.val, by have := b.isLt; omega⟩
  have hf_mono : StrictMono f := by
    intro b₁ b₂ hlt
    dsimp [f]
    split_ifs <;> simp only [Fin.lt_def] <;> omega
  have hf_mem : ∀ b, f b ∈ (lrMinValueSet pos x₀)ᶜ := by
    intro b
    simp only [lrMinValueSet, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, f]
    split_ifs <;> simp only [] <;> omega
  have heq := orderEmbOfFin_eq_of_strictMono (card_compl_fin (card_lrMinValueSet pos x₀))
    hf_mono hf_mem
  rw [congrFun heq a]
  dsimp [f]
  split_ifs <;> rfl

theorem lrMaxValueSet_compl_orderEmbOfFin {m : ℕ} (pos : Fin (m + 1))
    (x₀ : Fin (m - pos.val)) (a : Fin (m - pos.val)) :
    (((lrMaxValueSet pos x₀)ᶜ).orderEmbOfFin
      (card_compl_fin (card_lrMaxValueSet pos x₀)) a).val =
      if a.val < x₀.val then a.val else a.val + pos.val := by
  let f : Fin (m - pos.val) → Fin m := fun b ↦
    if hb : b.val < x₀.val then ⟨b.val, by have := x₀.isLt; omega⟩
    else ⟨b.val + pos.val, by have := b.isLt; omega⟩
  have hf_mono : StrictMono f := by
    intro b₁ b₂ hlt
    dsimp [f]
    split_ifs <;> simp only [Fin.lt_def] <;> omega
  have hf_mem : ∀ b, f b ∈ (lrMaxValueSet pos x₀)ᶜ := by
    intro b
    simp only [lrMaxValueSet, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, f]
    split_ifs <;> simp only [] <;> omega
  have heq := orderEmbOfFin_eq_of_strictMono (card_compl_fin (card_lrMaxValueSet pos x₀))
    hf_mono hf_mem
  rw [congrFun heq a]
  dsimp [f]
  split_ifs <;> rfl

private theorem card_filter_lt_fin {n : ℕ} (y : Fin n) :
    (Finset.univ.filter fun t : Fin n ↦ t < y).card = y.val := by
  have heq : (Finset.univ.filter fun t : Fin n ↦ t < y) =
      (Finset.range y.val).attach.image fun k ↦
        ⟨k.1, Nat.lt_trans (Finset.mem_range.mp k.2) y.isLt⟩ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Fin.ext_iff]
    exact ⟨fun ht ↦ ⟨⟨t.val, Finset.mem_range.mpr ht⟩, rfl⟩,
      fun ⟨k, hk⟩ ↦ Fin.lt_def.mpr (hk ▸ Finset.mem_range.mp k.2)⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]

theorem eq_lrMinValueSet_of_bounds {m : ℕ} {pos : Fin (m + 1)} {S : Finset (Fin m)}
    (hS : S.card = pos.val) (x₀ : Fin (m - pos.val))
    (h1 : ∀ s ∈ S, (Sᶜ).orderEmbOfFin (card_compl_fin hS) x₀ < s)
    (h2 : ∀ z ∈ Sᶜ, (Sᶜ).orderEmbOfFin (card_compl_fin hS) x₀ < z → ∀ s ∈ S, s < z) :
    S = lrMinValueSet pos x₀ := by
  let emb := (Sᶜ).orderEmbOfFin (card_compl_fin hS)
  have hy₀_val : (emb x₀).val = x₀.val := by
    have hlt_img : (Finset.univ.filter fun t : Fin m ↦ t < emb x₀) =
        (Finset.univ.filter fun a : Fin (m - pos.val) ↦ a < x₀).image emb := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ht
        have htSc : t ∈ Sᶜ := Finset.mem_compl.mpr fun htS ↦ not_lt_of_ge (h1 t htS).le ht
        have ht_in : t ∈ Finset.univ.image emb := by
          rw [Finset.image_orderEmbOfFin_univ]; exact htSc
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht_in
        exact ⟨a, emb.lt_iff_lt.mp ht, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact emb.lt_iff_lt.mpr ha
    have hcard := congrArg Finset.card hlt_img
    rw [Finset.card_image_of_injective _ emb.injective, card_filter_lt_fin, card_filter_lt_fin]
      at hcard
    exact hcard
  dsimp only [emb] at hy₀_val
  refine Finset.eq_of_subset_of_card_le (fun s hs ↦ ?_) (by rw [card_lrMinValueSet, hS])
  simp only [lrMinValueSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hy₀_val ▸ h1 s hs, ?_⟩
  by_contra hgt
  push Not at hgt
  have hnsub : ¬ lrMinValueSet pos x₀ ⊆ S := by
    intro hsub
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_lrMinValueSet, hS])
    rw [← heq] at hs
    simp only [lrMinValueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    omega
  obtain ⟨z, hzL, hzS⟩ := Finset.not_subset.mp hnsub
  simp only [lrMinValueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hzL
  have hlt_z : s < z :=
    h2 z (Finset.mem_compl.mpr hzS) (Fin.lt_def.mpr (by omega)) s hs
  omega

theorem eq_lrMaxValueSet_of_bounds {m : ℕ} {pos : Fin (m + 1)} {S : Finset (Fin m)}
    (hS : S.card = pos.val) (x₀ : Fin (m - pos.val))
    (h1 : ∀ s ∈ S, s < (Sᶜ).orderEmbOfFin (card_compl_fin hS) x₀)
    (h2 : ∀ z ∈ Sᶜ, z < (Sᶜ).orderEmbOfFin (card_compl_fin hS) x₀ → ∀ s ∈ S, z < s) :
    S = lrMaxValueSet pos x₀ := by
  let emb := (Sᶜ).orderEmbOfFin (card_compl_fin hS)
  have hsub_lt : S ⊆ Finset.univ.filter fun t : Fin m ↦ t < emb x₀ := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h1 s hs
  have hy₀_val : (emb x₀).val = x₀.val + pos.val := by
    have hdiff_img : (Finset.univ.filter fun t : Fin m ↦ t < emb x₀) \ S =
        (Finset.univ.filter fun a : Fin (m - pos.val) ↦ a < x₀).image emb := by
      ext t
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨ht, htS⟩
        have ht_in : t ∈ Finset.univ.image emb := by
          rw [Finset.image_orderEmbOfFin_univ]; exact Finset.mem_compl.mpr htS
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht_in
        exact ⟨a, emb.lt_iff_lt.mp ht, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨emb.lt_iff_lt.mpr ha,
          Finset.mem_compl.mp ((Sᶜ).orderEmbOfFin_mem (card_compl_fin hS) a)⟩
    have hcard := congrArg Finset.card hdiff_img
    have hsdiff := Finset.card_sdiff_add_card_eq_card hsub_lt
    rw [Finset.card_image_of_injective _ emb.injective, card_filter_lt_fin] at hcard
    rw [card_filter_lt_fin, hS] at hsdiff
    omega
  dsimp only [emb] at hy₀_val
  refine Finset.eq_of_subset_of_card_le (fun s hs ↦ ?_) (by rw [card_lrMaxValueSet, hS])
  simp only [lrMaxValueSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, hy₀_val ▸ h1 s hs⟩
  by_contra hlt
  push Not at hlt
  have hnsub : ¬ lrMaxValueSet pos x₀ ⊆ S := by
    intro hsub
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_lrMaxValueSet, hS])
    rw [← heq] at hs
    simp only [lrMaxValueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    omega
  obtain ⟨z, hzL, hzS⟩ := Finset.not_subset.mp hnsub
  simp only [lrMaxValueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hzL
  have hz_lt : z < s :=
    h2 z (Finset.mem_compl.mpr hzS) (Fin.lt_def.mpr (by omega)) s hs
  omega

end Papers.arxiv_2505_18295
