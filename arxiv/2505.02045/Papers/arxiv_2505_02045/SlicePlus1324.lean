module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "On two conjectures about
   pattern avoidance of cyclic permutations", arXiv:2505.02045,
   https://arxiv.org/abs/2505.02045. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02045.TwoAtSecond
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Section 4a: Slice Dichotomy, $\mathcal{A}_n^+$, and the $r = 3$ Slice

This module formalizes the first half of Section 4 of Junyao Pan's *On two conjectures about pattern
avoidance of cyclic permutations* (`arXiv:2505.02045`) under standard Lean axioms:
Lemma `\label{pan4-1}`, the definitions of $\mathcal{A}_n^\pm(1324, 1423; 213)\big|_2^r$,
Lemma `\label{pan4-2}`, Equation `\label{eq3}`, and Lemma `\label{pan4-3}`.

## Main declarations

- `Papers.arxiv_2505_02045.structure_of_mem_slice_1324_1423`:
  structural dichotomy of standard cycle forms in $\mathcal{A}_n(1324, 1423; 213)\big|_2^r$.
- `Papers.arxiv_2505_02045.val_stdCyclePerm_top_slice_1324_1423`,
  `Papers.arxiv_2505_02045.val_stdCyclePerm_three_slice_1324_1423`:
  boundary cases $r = n$ and $r = 3$ of Lemma `\label{pan4-1}`.
- `Papers.arxiv_2505_02045.cyclicAvoidsSlicePlus`,
  `Papers.arxiv_2505_02045.cyclicAvoidsSliceMinus`:
  the upper ($c_{r-1} = n$) and lower ($c_{r-1} \ne n$) halves of
  $\mathcal{A}_n(1324, 1423; 213)\big|_2^r$ ($4 \le r \le n$).
- `Papers.arxiv_2505_02045.card_cyclicAvoidsSlicePlus_lt`,
  `Papers.arxiv_2505_02045.card_cyclicAvoidsSlicePlus_top`,
  `Papers.arxiv_2505_02045.sum_card_cyclicAvoidsSlicePlus`:
  cardinality of $\mathcal{A}_n^+(1324, 1423; 213)\big|_2^r$ and its sum $\binom{n-3}{2} + 1$.
- `Papers.arxiv_2505_02045.card_cyclicAvoidsSlice_1324_1423_three`:
  cardinality of the $r = 3$ slice ($a_{n-2}(1324, 1423; 213)$).

## Source correspondence

- Lemma `\label{pan4-1}`: `structure_of_mem_slice_1324_1423`,
  `val_stdCyclePerm_top_slice_1324_1423`, `val_stdCyclePerm_three_slice_1324_1423`.
- Lemma `\label{pan4-2}`: `card_cyclicAvoidsSlicePlus_lt`, `card_cyclicAvoidsSlicePlus_top`.
- Equation `\label{eq3}`: `sum_card_cyclicAvoidsSlicePlus`.
- Lemma `\label{pan4-3}`: `card_cyclicAvoidsSlice_1324_1423_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_02045

section Section4a

/-- Any strictly increasing function `f : Fin k → ℕ` taking values in `[a, a + k)` satisfies
`f i = a + i.val`. -/
lemma strictMono_nat_eq_of_bounds {k a : ℕ} (f : Fin k → ℕ)
    (hmono : StrictMono f) (hlo : ∀ i : Fin k, a ≤ f i)
    (hhi : ∀ i : Fin k, f i < a + k) (i : Fin k) :
    f i = a + i.val := by
  have hge : ∀ (m : ℕ) (hm : m < k), a + m ≤ f ⟨m, hm⟩ := by
    intro m; induction m with
    | zero => intro hm; simpa using hlo ⟨0, hm⟩
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 : f ⟨m, by omega⟩ < f ⟨m + 1, hm⟩ := hmono (Fin.lt_def.mpr (by dsimp; omega))
      omega
  have hle : ∀ (d : ℕ) (hd : d < k), f ⟨k - 1 - d, by omega⟩ ≤ a + (k - 1 - d) := by
    intro d; induction d with
    | zero =>
      intro hd; have := hhi ⟨k - 1 - 0, by omega⟩; omega
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 : f ⟨k - 1 - (d + 1), by omega⟩ < f ⟨k - 1 - d, by omega⟩ :=
        hmono (Fin.lt_def.mpr (by dsimp; omega))
      omega
  have h1 := hge i.val i.isLt
  have h2 := hle (k - 1 - i.val) (by have := i.isLt; omega)
  have heq : (⟨k - 1 - (k - 1 - i.val), by have := i.isLt; omega⟩ : Fin k) = i :=
    Fin.ext (by dsimp; have := i.isLt; omega)
  rw [heq] at h2
  have hi_eq : (⟨i.val, i.isLt⟩ : Fin k) = i := rfl
  rw [hi_eq] at h1; omega

/-- If `c : Equiv.Perm (Fin n)` avoids `213` and achieves its maximum among `[lo, hi]` at `hi`,
then `c` is strictly increasing on `[lo, hi]`. -/
lemma strictMonoOn_of_avoids_perm213_max {n lo hi : ℕ} (hhi : hi < n)
    {c : Equiv.Perm (Fin n)} (h213 : c.AvoidsPattern PatternPerm.perm213)
    (hmax : ∀ x : Fin n, lo ≤ x.val → x.val < hi → c x < c ⟨hi, hhi⟩) :
    ∀ a b : Fin n, lo ≤ a.val → a < b → b.val ≤ hi → c a < c b := by
  intro a b halo hab hbhi
  rcases eq_or_lt_of_le hbhi with rfl | hblt
  · exact hmax a halo hab
  · by_contra hge
    have hgt : c b < c a := lt_of_le_of_ne (not_lt.mp hge) fun heq ↦ hab.ne (c.injective heq.symm)
    exact (Equiv.Perm.avoidsPattern_perm213_iff c).mp h213 a b ⟨hi, hhi⟩
      hab (Fin.lt_def.mpr hblt) ⟨hgt, hmax a halo (by have : a.val < b.val := hab; omega)⟩

/-- Structural classification for $2 < r < n$: if
$\pi \in \mathcal{A}_n(1324, 1423; 213)\big|_2^r$ with $2 < r < n$, then either
$c_2 < \dots < c_{r-1} = n$ (`HasIncreasingPrefixBeforeTwo r π` and
`(stdCyclePerm π ⟨r - 2, _⟩).val = n - 1`), or $3 < r < n$ and
$c_{r+1} < \dots < c_n < c_{r-1} = c_n + 1$ (`HasIncreasingTailAfterTwo r π` and
`(stdCyclePerm π ⟨r - 2, _⟩).val = n - r + 2`). -/
theorem structure_of_mem_slice_1324_1423 {n r : ℕ} (hr2 : 2 < r) (hrn : r < n)
    {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ cyclicAvoidsSlice n {perm1324, PatternPerm.perm1423} PatternPerm.perm213 r) :
    ((stdCyclePerm π ⟨r - 2, by omega⟩).val = n - 1 ∧ HasIncreasingPrefixBeforeTwo r π) ∨
      (3 < r ∧ (stdCyclePerm π ⟨r - 2, by omega⟩).val = n - r + 2 ∧
        (stdCyclePerm π ⟨n - 1, by omega⟩).val = n - r + 1 ∧
        HasIncreasingTailAfterTwo r π) := by
  rcases mem_cyclicAvoidsSlice.mp hπ with ⟨hfin, _, _, hrval⟩
  rcases mem_cyclicAvoidsFinset.mp hfin with ⟨hcyc, havS, h213⟩
  have h1324 : π.AvoidsPattern perm1324 ∧ π.AvoidsPattern PatternPerm.perm1423 :=
    ⟨havS perm1324 (by simp), havS PatternPerm.perm1423 (by simp)⟩
  by_cases htop : (stdCyclePerm π ⟨r - 2, by omega⟩).val = n - 1
  · refine Or.inl ⟨htop, hcyc, by omega, by omega, hrval, fun k hk1 hkr ↦ ?_⟩
    have hmono := strictMonoOn_of_avoids_perm213_max (lo := 1) (hi := r - 2) (by omega) h213
      fun x _ hxr ↦ Fin.lt_def.mpr <| by
        rw [htop]
        have := (stdCyclePerm π x).isLt
        have hne : (stdCyclePerm π x).val ≠ n - 1 := fun h ↦ by
          have hv := congrArg Fin.val ((stdCyclePerm π).injective (Fin.ext (h.trans htop.symm)))
          dsimp at hv; omega
        omega
    let f : Fin (r - 2) → ℕ := fun t ↦ (stdCyclePerm π ⟨t.val + 1, by have := t.isLt; omega⟩).val
    have hf_eq := strictMono_nat_eq_of_bounds (a := n - r + 2) f
      (fun a b hab ↦ hmono _ _ (by dsimp; omega)
        (Fin.lt_def.mpr (by dsimp; have : a.val < b.val := hab; omega))
        (by dsimp; have := b.isLt; omega))
      (fun t ↦ (val_stdCyclePerm_before_two_mem hπ (p := ⟨t.val + 1, by have := t.isLt; omega⟩)
        (by dsimp; omega) (by dsimp; have := t.isLt; omega)).1)
      (fun t ↦ by
        have := (stdCyclePerm π ⟨t.val + 1, by have := t.isLt; omega⟩).isLt; dsimp [f]; omega)
      ⟨k - 1, by omega⟩
    dsimp [f] at hf_eq
    have heq : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq] at hf_eq; omega
  · refine Or.inr ?_
    have hcr_bounds := val_stdCyclePerm_before_two_mem hπ (p := ⟨r - 2, by omega⟩)
      (by dsimp; omega) (by dsimp; omega)
    have hr3_gt : 3 < r := by omega
    have hcn_bounds := val_stdCyclePerm_after_two_mem hπ (q := ⟨n - 1, by omega⟩)
      (by dsimp; omega)
    have hgap_le : (stdCyclePerm π ⟨r - 2, by omega⟩).val ≤
        (stdCyclePerm π ⟨n - 1, by omega⟩).val + 1 := by
      by_contra hgt
      let i1 : Fin n := stdCyclePerm π ⟨n - 1, by omega⟩
      let i2 : Fin n := ⟨i1.val + 1, by dsimp [i1]; omega⟩
      let i3 : Fin n := stdCyclePerm π ⟨r - 2, by omega⟩
      let i4 : Fin n := ⟨i3.val + 1, by dsimp [i3]; omega⟩
      have hπ_i1 : (π i1).val = 0 := by
        dsimp [i1]; rw [apply_stdCyclePerm hcyc, finRotate_of_val_last (by dsimp; omega),
          stdCyclePerm_zero_apply]
      have hπ_i3 : (π i3).val = 1 := by
        dsimp [i3]; rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
        have heq : (⟨r - 2 + 1, by omega⟩ : Fin n) = ⟨r - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq, hrval]
      have h_ge2 : ∀ x : Fin n, x ≠ i1 → x ≠ i3 → 2 ≤ (π x).val := fun x hx1 hx3 ↦ by
        have h0 : (π x).val ≠ 0 := fun hv0 ↦ hx1 (π.injective (Fin.ext (hv0.trans hπ_i1.symm)))
        have h1 : (π x).val ≠ 1 := fun hv1 ↦ hx3 (π.injective (Fin.ext (hv1.trans hπ_i3.symm)))
        omega
      have hi2_ge2 : 2 ≤ (π i2).val := h_ge2 i2
        (fun h ↦ by have := congrArg Fin.val h; dsimp [i2] at this; omega)
        (fun h ↦ by have := congrArg Fin.val h; dsimp [i2, i1, i3] at this; omega)
      have hi4_ge2 : 2 ≤ (π i4).val := h_ge2 i4
        (fun h ↦ by have := congrArg Fin.val h; dsimp [i4, i1, i3] at this; omega)
        (fun h ↦ by have := congrArg Fin.val h; dsimp [i4] at this; omega)
      exact (avoidsPattern_perm1324_and_perm1423_iff π).mp h1324 i1 i2 i3 i4
        (Fin.lt_def.mpr (by dsimp [i2]; omega))
        (Fin.lt_def.mpr (by dsimp [i2, i1, i3]; omega))
        (Fin.lt_def.mpr (by dsimp [i4]; omega))
        ⟨Fin.lt_def.mpr (by rw [hπ_i1, hπ_i3]; decide),
         Fin.lt_def.mpr (by rw [hπ_i3]; omega),
         Fin.lt_def.mpr (by rw [hπ_i3]; omega)⟩
    have hcr_eq : (stdCyclePerm π ⟨r - 2, by omega⟩).val = n - r + 2 := by omega
    have hcn_eq : (stdCyclePerm π ⟨n - 1, by omega⟩).val = n - r + 1 := by omega
    refine ⟨hr3_gt, hcr_eq, hcn_eq, hcyc, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
    · have heq : (⟨r - 1 + 0, ht⟩ : Fin n) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp)
      rw [heq]; exact hrval
    · have hmono := strictMonoOn_of_avoids_perm213_max (lo := r) (hi := n - 1) (by omega) h213
        fun x hxr hxn ↦ Fin.lt_def.mpr <| by
          rw [hcn_eq]
          have hle := (val_stdCyclePerm_after_two_mem hπ (q := x) (by omega)).2
          have hne : (stdCyclePerm π x).val ≠ n - r + 1 := fun h ↦ by
            have hv := congrArg Fin.val ((stdCyclePerm π).injective (Fin.ext (h.trans hcn_eq.symm)))
            dsimp at hv; omega
          omega
      let f : Fin (n - r) → ℕ := fun s ↦ (stdCyclePerm π ⟨r + s.val, by have := s.isLt; omega⟩).val
      have hf_eq := strictMono_nat_eq_of_bounds (a := 2) f
        (fun a b hab ↦ hmono _ _ (by dsimp; omega)
          (Fin.lt_def.mpr (by dsimp; have : a.val < b.val := hab; omega))
          (by dsimp; have := b.isLt; omega))
        (fun s ↦ (val_stdCyclePerm_after_two_mem hπ
          (q := ⟨r + s.val, by have := s.isLt; omega⟩) (by dsimp; omega)).1)
        (fun s ↦ by
          have := (val_stdCyclePerm_after_two_mem hπ
            (q := ⟨r + s.val, by have := s.isLt; omega⟩) (by dsimp; omega)).2
          dsimp [f]; omega)
        ⟨t - 1, by omega⟩
      dsimp [f] at hf_eq
      have heq : (⟨r + (t - 1), by omega⟩ : Fin n) = ⟨r - 1 + t, ht⟩ := Fin.ext (by dsimp; omega)
      rw [heq] at hf_eq; omega

/-- Boundary case $r = n$ of the structural lemma: for $n \ge 3$ and
$\pi \in \mathcal{A}_n(1324, 1423; 213)\big|_2^n$, either $c_{n-1} = n$
(`(stdCyclePerm π ⟨n - 2, _⟩).val = n - 1`) or $c_{n-1} = 3$
(`(stdCyclePerm π ⟨n - 2, _⟩).val = 2`). -/
theorem val_stdCyclePerm_top_slice_1324_1423 {n : ℕ} (hn3 : 3 ≤ n) {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ cyclicAvoidsSlice n {perm1324, PatternPerm.perm1423} PatternPerm.perm213 n) :
    (stdCyclePerm π ⟨n - 2, by omega⟩).val = n - 1 ∨
      (stdCyclePerm π ⟨n - 2, by omega⟩).val = 2 := by
  rcases mem_cyclicAvoidsSlice.mp hπ with ⟨hfin, _, _, hrval⟩
  rcases mem_cyclicAvoidsFinset.mp hfin with ⟨hcyc, havS, _⟩
  have h1324 : π.AvoidsPattern perm1324 ∧ π.AvoidsPattern PatternPerm.perm1423 :=
    ⟨havS perm1324 (by simp), havS PatternPerm.perm1423 (by simp)⟩
  have hbounds := val_stdCyclePerm_before_two_mem hπ (p := ⟨n - 2, by omega⟩)
    (by dsimp; omega) (by dsimp; omega)
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hne_top, hne_two⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := stdCyclePerm π ⟨n - 2, by omega⟩
  let i4 : Fin n := ⟨i3.val + 1, by dsimp [i3]; omega⟩
  have hπ_i1 : (π i1).val = 0 := by
    have hr1 : stdCyclePerm π ⟨n - 1, by omega⟩ = i1 := Fin.ext hrval
    rw [← hr1, apply_stdCyclePerm hcyc, finRotate_of_val_last (by dsimp; omega),
      stdCyclePerm_zero_apply]
  have hπ_i3 : (π i3).val = 1 := by
    dsimp [i3]; rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
    have heq : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq, hrval]
  have h_ge2 : ∀ x : Fin n, x ≠ i1 → x ≠ i3 → 2 ≤ (π x).val := fun x hx1 hx3 ↦ by
    have h0 : (π x).val ≠ 0 := fun hv0 ↦ hx1 (π.injective (Fin.ext (hv0.trans hπ_i1.symm)))
    have h1 : (π x).val ≠ 1 := fun hv1 ↦ hx3 (π.injective (Fin.ext (hv1.trans hπ_i3.symm)))
    omega
  have hi2_ge2 : 2 ≤ (π i2).val := h_ge2 i2
    (fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega)
    (fun h ↦ by have := congrArg Fin.val h; dsimp [i2, i3] at this; omega)
  have hi4_ge2 : 2 ≤ (π i4).val := h_ge2 i4
    (fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i4, i3] at this; omega)
    (fun h ↦ by have := congrArg Fin.val h; dsimp [i4] at this; omega)
  exact (avoidsPattern_perm1324_and_perm1423_iff π).mp h1324 i1 i2 i3 i4
    (Fin.lt_def.mpr (by dsimp [i1, i2]; omega))
    (Fin.lt_def.mpr (by dsimp [i2, i3]; omega))
    (Fin.lt_def.mpr (by dsimp [i4]; omega))
    ⟨Fin.lt_def.mpr (by rw [hπ_i1, hπ_i3]; decide),
     Fin.lt_def.mpr (by rw [hπ_i3]; omega),
     Fin.lt_def.mpr (by rw [hπ_i3]; omega)⟩

/-- Boundary case $r = 3$ of the structural lemma: for $n \ge 3$ and
$\pi \in \mathcal{A}_n(1324, 1423; 213)\big|_2^3$, $c_2 = n$
(`(stdCyclePerm π ⟨1, _⟩).val = n - 1`). -/
theorem val_stdCyclePerm_three_slice_1324_1423 {n : ℕ} (hn3 : 3 ≤ n) {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ cyclicAvoidsSlice n {perm1324, PatternPerm.perm1423} PatternPerm.perm213 3) :
    (stdCyclePerm π ⟨1, by omega⟩).val = n - 1 := by
  have h := val_stdCyclePerm_before_two_mem hπ (p := ⟨1, by omega⟩) (by dsimp; omega)
    (by dsimp; omega)
  omega

/-- The upper subset $\mathcal{A}_n^+(1324, 1423; 213)\big|_2^r$ ($4 \le r \le n$) where
$c_{r-1} = n$ (`(stdCyclePerm π ⟨r - 2, _⟩).val = n - 1`). -/
def cyclicAvoidsSlicePlus (n r : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (cyclicAvoidsSlice n {perm1324, PatternPerm.perm1423} PatternPerm.perm213 r).filter fun π ↦
    ∃ (_ : 4 ≤ r) (_ : r ≤ n), (stdCyclePerm π ⟨r - 2, by omega⟩).val = n - 1

/-- The lower subset $\mathcal{A}_n^-(1324, 1423; 213)\big|_2^r$ ($4 \le r \le n$) where
$c_{r-1} \ne n$ (`(stdCyclePerm π ⟨r - 2, _⟩).val ≠ n - 1`). -/
def cyclicAvoidsSliceMinus (n r : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (cyclicAvoidsSlice n {perm1324, PatternPerm.perm1423} PatternPerm.perm213 r).filter fun π ↦
    ∃ (_ : 4 ≤ r) (_ : r ≤ n), (stdCyclePerm π ⟨r - 2, by omega⟩).val ≠ n - 1

theorem cyclicAvoidsSlicePlus_def (n r : ℕ) :
    cyclicAvoidsSlicePlus n r =
      (cyclicAvoidsSlice n {perm1324, PatternPerm.perm1423} PatternPerm.perm213 r).filter fun π ↦
        ∃ (_ : 4 ≤ r) (_ : r ≤ n), (stdCyclePerm π ⟨r - 2, by omega⟩).val = n - 1 :=
  rfl

theorem cyclicAvoidsSliceMinus_def (n r : ℕ) :
    cyclicAvoidsSliceMinus n r =
      (cyclicAvoidsSlice n {perm1324, PatternPerm.perm1423} PatternPerm.perm213 r).filter fun π ↦
        ∃ (_ : 4 ≤ r) (_ : r ≤ n), (stdCyclePerm π ⟨r - 2, by omega⟩).val ≠ n - 1 :=
  rfl

@[simp, grind =] theorem mem_cyclicAvoidsSlicePlus {n r : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ cyclicAvoidsSlicePlus n r ↔
      π ∈ cyclicAvoidsSlice n {perm1324, PatternPerm.perm1423} PatternPerm.perm213 r ∧
        ∃ (_ : 4 ≤ r) (_ : r ≤ n), (stdCyclePerm π ⟨r - 2, by omega⟩).val = n - 1 := by
  simp [cyclicAvoidsSlicePlus]

@[simp, grind =] theorem mem_cyclicAvoidsSliceMinus {n r : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ cyclicAvoidsSliceMinus n r ↔
      π ∈ cyclicAvoidsSlice n {perm1324, PatternPerm.perm1423} PatternPerm.perm213 r ∧
        ∃ (_ : 4 ≤ r) (_ : r ≤ n), (stdCyclePerm π ⟨r - 2, by omega⟩).val ≠ n - 1 := by
  simp [cyclicAvoidsSliceMinus]

/-- Partition of the $r$-slice ($4 \le r \le n$) into $\mathcal{A}_n^+$ and $\mathcal{A}_n^-$. -/
theorem card_cyclicAvoidsSlice_eq_plus_add_minus {n r : ℕ} (hr4 : 4 ≤ r) (hrn : r ≤ n) :
    (cyclicAvoidsSlice n {perm1324, PatternPerm.perm1423} PatternPerm.perm213 r).card =
      (cyclicAvoidsSlicePlus n r).card + (cyclicAvoidsSliceMinus n r).card := by
  have hunion : cyclicAvoidsSlicePlus n r ∪ cyclicAvoidsSliceMinus n r =
      cyclicAvoidsSlice n {perm1324, PatternPerm.perm1423} PatternPerm.perm213 r := by
    ext π
    simp only [Finset.mem_union, mem_cyclicAvoidsSlicePlus, mem_cyclicAvoidsSliceMinus]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hπ ↦ ?_⟩
    by_cases htop : (stdCyclePerm π ⟨r - 2, by omega⟩).val = n - 1
    · exact Or.inl ⟨hπ, hr4, hrn, htop⟩
    · exact Or.inr ⟨hπ, hr4, hrn, htop⟩
  have hdisj : Disjoint (cyclicAvoidsSlicePlus n r) (cyclicAvoidsSliceMinus n r) :=
    Finset.disjoint_left.mpr fun π hp hm ↦
      (mem_cyclicAvoidsSliceMinus.mp hm).2.2.2 (mem_cyclicAvoidsSlicePlus.mp hp).2.2.2
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- For $4 \le r < n$, $|\mathcal{A}_n^+(1324, 1423; 213)\big|_2^r| = n - r$. -/
theorem card_cyclicAvoidsSlicePlus_lt {n r : ℕ} (hr4 : 4 ≤ r) (hrn : r < n) :
    (cyclicAvoidsSlicePlus n r).card = n - r := by
  have hr3 : 3 ≤ r := by omega
  have hrn_le : r ≤ n := by omega
  let m := n - r + 1
  have h_sub : ∀ π : Equiv.Perm (Fin n),
      π ∈ cyclicAvoidsSlicePlus n r → HasIncreasingPrefixBeforeTwo r π := fun π hπ ↦ by
    rcases mem_cyclicAvoidsSlicePlus.mp hπ with ⟨hs, _, _, htop⟩
    rcases structure_of_mem_slice_1324_1423 (by omega) hrn hs with ⟨_, hpref⟩ | ⟨_, hcr, _, _⟩
    · exact hpref
    · omega
  have h_inv_mem : ∀ π' : Equiv.Perm (Fin m),
      π' ∈ cyclicAvoidsFinset m {PatternPerm.perm132} PatternPerm.perm213 →
      expandPrefixBeforeTwo n r hr3 hrn_le π' ∈ cyclicAvoidsSlicePlus n r := fun π' hπ' ↦ by
    rcases mem_cyclicAvoidsFinset.mp hπ' with ⟨hcyc', hav', h213'⟩
    have hpref := hasIncreasingPrefixBeforeTwo_expandPrefixBeforeTwo hr3 hrn_le π'
    have hright : contractPrefixBeforeTwo hpref = π' :=
      Subtype.mk_eq_mk.mp ((prefixBeforeTwoEquiv n r hr3 hrn_le).right_inv ⟨π', hcyc'⟩)
    have h213 :
        (stdCyclePerm (expandPrefixBeforeTwo n r hr3 hrn_le π')).AvoidsPattern
          PatternPerm.perm213 :=
      (avoidsPattern_perm213_stdCyclePerm_contractPrefixBeforeTwo_iff hpref).mp
        (by rw [hright]; exact h213')
    have hpair : (expandPrefixBeforeTwo n r hr3 hrn_le π').AvoidsPattern perm1324 ∧
        (expandPrefixBeforeTwo n r hr3 hrn_le π').AvoidsPattern PatternPerm.perm1423 :=
      (avoidsPattern_perm1324_1423_contractPrefixBeforeTwo_iff hr4 hrn hpref).mp
        (by rw [hright]; exact hav' PatternPerm.perm132 (by simp))
    have hslice : expandPrefixBeforeTwo n r hr3 hrn_le π' ∈
        cyclicAvoidsSlice n {perm1324, PatternPerm.perm1423} PatternPerm.perm213 r := by
      refine (mem_cyclicAvoidsSlice_of_bounds (by omega) hrn_le).mpr
        ⟨mem_cyclicAvoidsFinset.mpr ⟨hpref.1, fun σ hσ ↦ ?_, h213⟩, hpref.2.2.2.1⟩
      rcases Finset.mem_insert.mp hσ with hσ1 | hσ2
      · rw [hσ1]; exact hpair.1
      · rw [Finset.mem_singleton.mp hσ2]; exact hpair.2
    refine mem_cyclicAvoidsSlicePlus.mpr ⟨hslice, hr4, hrn_le, ?_⟩
    rw [hpref.2.2.2.2 (r - 2) (by omega) (by omega)]; omega
  have h_fwd_mem : ∀ π : Equiv.Perm (Fin n),
      (hπ : π ∈ cyclicAvoidsSlicePlus n r) →
      contractPrefixBeforeTwo (h_sub π hπ) ∈
        cyclicAvoidsFinset m {PatternPerm.perm132} PatternPerm.perm213 := fun π hπ ↦ by
    have hpref := h_sub π hπ
    rcases mem_cyclicAvoidsFinset.mp
      (mem_cyclicAvoidsSlice.mp (mem_cyclicAvoidsSlicePlus.mp hπ).1).1 with ⟨_, hav, h213⟩
    have h132 := (avoidsPattern_perm1324_1423_contractPrefixBeforeTwo_iff hr4 hrn hpref).mpr
      ⟨hav perm1324 (by simp), hav PatternPerm.perm1423 (by simp)⟩
    refine mem_cyclicAvoidsFinset.mpr
      ⟨isCyclicPerm_contractPrefixBeforeTwo hpref,
        fun σ hσ ↦ (Finset.mem_singleton.mp hσ) ▸ h132,
        (avoidsPattern_perm213_stdCyclePerm_contractPrefixBeforeTwo_iff hpref).mpr h213⟩
  have hcard_eq : (cyclicAvoidsSlicePlus n r).card =
      cyclicAvoidsCount m {PatternPerm.perm132} PatternPerm.perm213 := by
    rw [cyclicAvoidsCount_def]
    refine Finset.card_bij (fun π hπ ↦ contractPrefixBeforeTwo (h_sub π hπ))
      (fun π hπ ↦ h_fwd_mem π hπ) ?_ ?_
    · intro π1 hπ1 π2 hπ2 heq
      have h1 : expandPrefixBeforeTwo n r hr3 hrn_le (contractPrefixBeforeTwo (h_sub π1 hπ1)) =
          π1 := Subtype.mk_eq_mk.mp
            ((prefixBeforeTwoEquiv n r hr3 hrn_le).left_inv ⟨π1, h_sub π1 hπ1⟩)
      have h2 : expandPrefixBeforeTwo n r hr3 hrn_le (contractPrefixBeforeTwo (h_sub π2 hπ2)) =
          π2 := Subtype.mk_eq_mk.mp
            ((prefixBeforeTwoEquiv n r hr3 hrn_le).left_inv ⟨π2, h_sub π2 hπ2⟩)
      rw [← h1, ← h2, heq]
    · intro π' hπ'
      refine ⟨expandPrefixBeforeTwo n r hr3 hrn_le π', h_inv_mem π' hπ', ?_⟩
      exact Subtype.mk_eq_mk.mp
        ((prefixBeforeTwoEquiv n r hr3 hrn_le).right_inv ⟨π', (mem_cyclicAvoidsFinset.mp hπ').1⟩)
  rw [hcard_eq, cyclicAvoidsCount_perm132_perm213 (by dsimp [m]; omega)]; dsimp [m]

/-- For $n \ge 4$, $|\mathcal{A}_n^+(1324, 1423; 213)\big|_2^n| = 1$. -/
theorem card_cyclicAvoidsSlicePlus_top {n : ℕ} (hn4 : 4 ≤ n) :
    (cyclicAvoidsSlicePlus n n).card = 1 := by
  let π0 : Equiv.Perm (Fin n) := expandPrefixBeforeTwo n n (by omega) le_rfl 1
  have hpref0 := hasIncreasingPrefixBeforeTwo_expandPrefixBeforeTwo (n := n) (r := n)
    (by omega) le_rfl 1
  have hsing : cyclicAvoidsSlicePlus n n = {π0} := by
    ext π
    rw [Finset.mem_singleton]
    constructor
    · intro hπ
      rcases mem_cyclicAvoidsSlicePlus.mp hπ with ⟨hs, _, _, htop⟩
      rcases mem_cyclicAvoidsSlice.mp hs with ⟨hfin, _, _, hrval⟩
      rcases mem_cyclicAvoidsFinset.mp hfin with ⟨hcyc, _, h213⟩
      have hpref : HasIncreasingPrefixBeforeTwo n π := by
        refine ⟨hcyc, by omega, le_rfl, hrval, fun k hk1 hkn ↦ ?_⟩
        have hmono := strictMonoOn_of_avoids_perm213_max (lo := 1) (hi := n - 2) (by omega) h213
          fun x _ hxn ↦ Fin.lt_def.mpr <| by
            rw [htop]
            have := (stdCyclePerm π x).isLt
            have hne : (stdCyclePerm π x).val ≠ n - 1 := fun h ↦ by
              have hv := congrArg Fin.val ((stdCyclePerm π).injective
                (Fin.ext (h.trans htop.symm)))
              dsimp at hv; omega
            omega
        let f : Fin (n - 2) → ℕ := fun t ↦
          (stdCyclePerm π ⟨t.val + 1, by have := t.isLt; omega⟩).val
        have hf_eq := strictMono_nat_eq_of_bounds (a := 2) f
          (fun a b hab ↦ hmono _ _ (by dsimp; omega)
            (Fin.lt_def.mpr (by dsimp; have : a.val < b.val := hab; omega))
            (by dsimp; have := b.isLt; omega))
          (fun t ↦ by
            have := (val_stdCyclePerm_before_two_mem hs
              (p := ⟨t.val + 1, by have := t.isLt; omega⟩) (by dsimp; omega)
              (by dsimp; have := t.isLt; omega)).1
            dsimp [f]; omega)
          (fun t ↦ by
            have := (stdCyclePerm π ⟨t.val + 1, by have := t.isLt; omega⟩).isLt
            dsimp [f]; omega)
          ⟨k - 1, by omega⟩
        dsimp [f] at hf_eq
        have heq : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq] at hf_eq; omega
      have hsub1 : ∀ ω : Equiv.Perm (Fin (n - n + 1)), ω = 1 := fun ω ↦ by
        ext i; have := i.isLt; have := (ω i).isLt; change (ω i).val = i.val; omega
      have h1_eq : contractPrefixBeforeTwo hpref = 1 := hsub1 _
      have hleft : expandPrefixBeforeTwo n n (by omega) le_rfl (contractPrefixBeforeTwo hpref) =
          π := Subtype.mk_eq_mk.mp
            ((prefixBeforeTwoEquiv n n (by omega) le_rfl).left_inv ⟨π, hpref⟩)
      rw [h1_eq] at hleft; exact hleft.symm
    · intro h; subst h
      have hsub1 : ∀ ω : Equiv.Perm (Fin (n - n + 1)), ω = 1 := fun ω ↦ by
        ext i; have := i.isLt; have := (ω i).isLt; change (ω i).val = i.val; omega
      have hright : contractPrefixBeforeTwo hpref0 = 1 := hsub1 _
      have h213 : (stdCyclePerm π0).AvoidsPattern PatternPerm.perm213 :=
        (avoidsPattern_perm213_stdCyclePerm_contractPrefixBeforeTwo_iff hpref0).mp
          (by
            rw [hright, Equiv.Perm.avoidsPattern_perm213_iff]
            intro a b _ hab _ _
            have := a.isLt; have := b.isLt; have : a.val < b.val := hab; omega)
      have hval_π0 : ∀ x : Fin n,
          (π0 x).val =
            if x.val = 0 then 2
            else if x.val = 1 then 0
            else if x.val < n - 1 then x.val + 1
            else 1 := fun x ↦ by
        by_cases hx0 : x.val = 0
        · have hx_eq : x = ⟨0, by omega⟩ := Fin.ext hx0
          rw [ite_eq_left hx0, hx_eq, ← stdCyclePerm_one_apply hpref0.1 (by omega),
            hpref0.2.2.2.2 1 le_rfl (by omega)]; omega
        · rw [ite_eq_right hx0]
          by_cases hx1 : x.val = 1
          · have hx_eq : x = stdCyclePerm π0 ⟨n - 1, by omega⟩ :=
              Fin.ext (hx1.trans hpref0.2.2.2.1.symm)
            rw [ite_eq_left hx1, hx_eq, apply_stdCyclePerm hpref0.1,
              finRotate_of_val_last (by dsimp; omega), stdCyclePerm_zero_apply]
          · rw [ite_eq_right hx1]
            by_cases hxn : x.val < n - 1
            · rw [ite_eq_left hxn]
              have hk : stdCyclePerm π0 ⟨x.val - 1, by omega⟩ = x := Fin.ext (by
                rw [hpref0.2.2.2.2 (x.val - 1) (by omega) (by omega)]; omega)
              rw [← hk, apply_stdCyclePerm hpref0.1, finRotate_of_val_lt (by dsimp; omega)]
              by_cases hxn2 : x.val - 1 + 1 < n - 1
              · rw [hpref0.2.2.2.2 (x.val - 1 + 1) (by omega) hxn2]; omega
              · omega
            · rw [ite_eq_right hxn]
              have hx_eq : stdCyclePerm π0 ⟨n - 2, by omega⟩ = x := Fin.ext (by
                rw [hpref0.2.2.2.2 (n - 2) (by omega) (by omega)]
                have := x.isLt; omega)
              rw [← hx_eq, apply_stdCyclePerm hpref0.1, finRotate_of_val_lt (by dsimp; omega)]
              have heq_idx : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [heq_idx, hpref0.2.2.2.1]
      have h1324 : π0.AvoidsPattern perm1324 ∧ π0.AvoidsPattern PatternPerm.perm1423 := by
        rw [avoidsPattern_perm1324_and_perm1423_iff]
        intro i j k l hij hjk hkl ⟨hik, hkj, hkl'⟩
        have hi' : i.val < j.val := hij
        have hj' : j.val < k.val := hjk
        have hk' : k.val < l.val := hkl
        have h1 : (π0 i).val < (π0 k).val := hik
        have h2 : (π0 k).val < (π0 j).val := hkj
        have h3 : (π0 k).val < (π0 l).val := hkl'
        rw [hval_π0 i, hval_π0 k] at h1
        rw [hval_π0 k, hval_π0 j] at h2
        rw [hval_π0 k, hval_π0 l] at h3
        have := l.isLt
        split_ifs at h1 h2 h3 <;> omega
      have hslice : π0 ∈
          cyclicAvoidsSlice n {perm1324, PatternPerm.perm1423} PatternPerm.perm213 n := by
        refine (mem_cyclicAvoidsSlice_of_bounds (by omega) le_rfl).mpr
          ⟨mem_cyclicAvoidsFinset.mpr ⟨hpref0.1, fun σ hσ ↦ ?_, h213⟩, hpref0.2.2.2.1⟩
        rcases Finset.mem_insert.mp hσ with hσ1 | hσ2
        · rw [hσ1]; exact h1324.1
        · rw [Finset.mem_singleton.mp hσ2]; exact h1324.2
      refine mem_cyclicAvoidsSlicePlus.mpr ⟨hslice, hn4, le_rfl, ?_⟩
      rw [hpref0.2.2.2.2 (n - 2) (by omega) (by omega)]; omega
  rw [hsing, Finset.card_singleton]

private lemma sum_Ico_sub {m : ℕ} :
    ∑ r ∈ Finset.Ico 0 m, (m - r) = (m + 1).choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsum : ∑ r ∈ Finset.Ico 0 (m + 1), (m + 1 - r) =
        (m + 1) + ∑ r ∈ Finset.Ico 0 m, (m - r) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), Nat.sub_zero]
      congr 1
      refine Finset.sum_bij (fun r _ ↦ r - 1) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
      · intro r1 hr1 r2 hr2 heq; rw [Finset.mem_Ico] at hr1 hr2; omega
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; rw [Finset.mem_Ico] at hr; omega
    have hch : (m + 1 + 1).choose 2 = (m + 1) + (m + 1).choose 2 := by
      have h := Nat.choose_succ_succ (m + 1) 1
      rw [Nat.choose_one_right] at h
      exact h
    have heq2 : m + 2 = m + 1 + 1 := by omega
    rw [heq2, hch, hsum, ih]

/-- Sum of $|\mathcal{A}_n^+(1324, 1423; 213)\big|_2^r|$ over $4 \le r \le n$ ($n \ge 4$):
$\sum_{r=4}^n |\mathcal{A}_n^+(1324, 1423; 213)\big|_2^r| = \binom{n-3}{2} + 1$. -/
theorem sum_card_cyclicAvoidsSlicePlus {n : ℕ} (hn4 : 4 ≤ n) :
    ∑ r ∈ Finset.Icc 4 n, (cyclicAvoidsSlicePlus n r).card = (n - 3).choose 2 + 1 := by
  have hsplit : Finset.Icc 4 n = insert n (Finset.Ico 4 n) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp), card_cyclicAvoidsSlicePlus_top hn4]
  have hsum : ∑ r ∈ Finset.Ico 4 n, (cyclicAvoidsSlicePlus n r).card =
      ∑ k ∈ Finset.Ico 0 (n - 4), (n - 4 - k) := by
    refine Finset.sum_bij (fun r _ ↦ r - 4) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
    · intro r1 hr1 r2 hr2 heq; rw [Finset.mem_Ico] at hr1 hr2; omega
    · intro k hk; rw [Finset.mem_Ico] at hk
      exact ⟨k + 4, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; rw [Finset.mem_Ico] at hr
      rw [card_cyclicAvoidsSlicePlus_lt hr.1 hr.2]; omega
  rw [hsum, sum_Ico_sub, show n - 4 + 1 = n - 3 by omega, add_comm]

/-- For $n \ge 5$ (including $n \ge 6$),
$|\mathcal{A}_n(1324, 1423; 213)\big|_2^3| = a_{n-2}(1324, 1423; 213)$. -/
theorem card_cyclicAvoidsSlice_1324_1423_three {n : ℕ} (hn5 : 5 ≤ n) :
    (cyclicAvoidsSlice n {perm1324, PatternPerm.perm1423} PatternPerm.perm213 3).card =
      cyclicAvoidsCount (n - 2) {perm1324, PatternPerm.perm1423} PatternPerm.perm213 := by
  have hr3 : (3 : ℕ) ≤ 3 := le_rfl
  have hrn : 3 < n := by omega
  have hrn_le : 3 ≤ n := by omega
  have h_iff : ∀ {π : Equiv.Perm (Fin n)} (hπ : HasIncreasingPrefixBeforeTwo 3 π),
      ((contractPrefixBeforeTwo hπ).AvoidsPattern perm1324 ∧
        (contractPrefixBeforeTwo hπ).AvoidsPattern PatternPerm.perm1423) ↔
      (π.AvoidsPattern perm1324 ∧ π.AvoidsPattern PatternPerm.perm1423) := by
    intro π hπ
    let m := n - 3 + 1
    let π' := contractPrefixBeforeTwo hπ
    rcases oneLine_of_hasIncreasingPrefixBeforeTwo hrn hπ with ⟨h0, _, hn1, hcn, hu⟩
    have hbounds : ∀ (u : ℕ) (hum : u < m), u + 1 ≠ (stdCyclePerm π ⟨n - 1, by omega⟩).val →
        2 ≤ (π ⟨u + 1, by dsimp [m] at hum; omega⟩).val := fun u hum hne ↦ by
      have hne0 : (π ⟨u + 1, by dsimp [m] at hum; omega⟩).val ≠ 0 := fun hv0 ↦
        hne (congrArg Fin.val (π.injective (Fin.ext (hv0.trans hcn.symm))))
      have hne1 : (π ⟨u + 1, by dsimp [m] at hum; omega⟩).val ≠ 1 := fun hv1 ↦ by
        have := congrArg Fin.val (π.injective (Fin.ext (hv1.trans hn1.symm)))
        dsimp [m] at *; omega
      omega
    have hrel : ∀ u : Fin m,
        (π ⟨u.val + 1, by have := u.isLt; dsimp [m] at *; omega⟩).val =
          if (π' u).val = 0 then 0 else (π' u).val + 1 := fun u ↦ by
      have hu_eq := hu u.val u.isLt
      have hu_cast : (⟨u.val, u.isLt⟩ : Fin m) = u := rfl
      rw [hu_cast] at hu_eq
      by_cases hcn_eq : u.val + 1 = (stdCyclePerm π ⟨n - 1, by omega⟩).val
      · rw [ite_eq_left hcn_eq] at hu_eq
        have hpt : (⟨u.val + 1, by have := u.isLt; dsimp [m] at *; omega⟩ : Fin n) =
            stdCyclePerm π ⟨n - 1, by omega⟩ := Fin.ext hcn_eq
        rw [ite_eq_left hu_eq, hpt, hcn]
      · rw [ite_eq_right hcn_eq] at hu_eq
        have hb := hbounds u.val u.isLt hcn_eq
        have hu_eq' : (π' u).val = (π ⟨u.val + 1, by dsimp [m] at *; omega⟩).val - 1 := hu_eq
        have hne0 : (π' u).val ≠ 0 := by omega
        rw [ite_eq_right hne0]; omega
    rw [avoidsPattern_perm1324_and_perm1423_iff, avoidsPattern_perm1324_and_perm1423_iff]
    constructor
    · intro h' i j k l hij hjk hkl ⟨hik, hkj, hkl'⟩
      have hi_pos : 0 < i.val := by
        by_contra hi0
        have hi_eq : i = ⟨0, by omega⟩ := Fin.ext (Nat.eq_zero_of_not_pos hi0)
        have hv0 : (π i).val = n - 1 := by
          have : (π ⟨0, by omega⟩).val = m + 1 := h0
          rw [hi_eq, this]; dsimp [m]; omega
        have := (π k).isLt; have : (π i).val < (π k).val := hik; omega
      have hl_lt : l.val < n - 1 := by
        by_contra hge
        have hlt_n : l.val < n := l.isLt
        have hl_val : l.val = n - 1 := by omega
        have hl_eq : l = ⟨n - 1, by omega⟩ := Fin.ext hl_val
        have hvl : (π l).val = 1 := by rw [hl_eq]; exact hn1
        have h1 : (π i).val < (π k).val := hik
        have h2 : (π k).val < (π l).val := hkl'
        omega
      have hij' : i.val < j.val := hij
      have hjk' : j.val < k.val := hjk
      have hkl'' : k.val < l.val := hkl
      let ui : Fin m := ⟨i.val - 1, by dsimp [m]; omega⟩
      let uj : Fin m := ⟨j.val - 1, by dsimp [m]; omega⟩
      let uk : Fin m := ⟨k.val - 1, by dsimp [m]; omega⟩
      let ul : Fin m := ⟨l.val - 1, by dsimp [m]; omega⟩
      have hi_eq : (⟨ui.val + 1, by have := ui.isLt; dsimp [m] at *; omega⟩ : Fin n) = i :=
        Fin.ext (by dsimp [ui]; omega)
      have hj_eq : (⟨uj.val + 1, by have := uj.isLt; dsimp [m] at *; omega⟩ : Fin n) = j :=
        Fin.ext (by dsimp [uj]; omega)
      have hk_eq : (⟨uk.val + 1, by have := uk.isLt; dsimp [m] at *; omega⟩ : Fin n) = k :=
        Fin.ext (by dsimp [uk]; omega)
      have hl_eq : (⟨ul.val + 1, by have := ul.isLt; dsimp [m] at *; omega⟩ : Fin n) = l :=
        Fin.ext (by dsimp [ul]; omega)
      have h1 : (π ⟨ui.val + 1, by have := ui.isLt; dsimp [m] at *; omega⟩).val <
          (π ⟨uk.val + 1, by have := uk.isLt; dsimp [m] at *; omega⟩).val := by
        rw [hi_eq, hk_eq]; exact hik
      have h2 : (π ⟨uk.val + 1, by have := uk.isLt; dsimp [m] at *; omega⟩).val <
          (π ⟨uj.val + 1, by have := uj.isLt; dsimp [m] at *; omega⟩).val := by
        rw [hk_eq, hj_eq]; exact hkj
      have h3 : (π ⟨uk.val + 1, by have := uk.isLt; dsimp [m] at *; omega⟩).val <
          (π ⟨ul.val + 1, by have := ul.isLt; dsimp [m] at *; omega⟩).val := by
        rw [hk_eq, hl_eq]; exact hkl'
      rw [hrel ui, hrel uk] at h1
      rw [hrel uk, hrel uj] at h2
      rw [hrel uk, hrel ul] at h3
      refine h' ui uj uk ul (Fin.lt_def.mpr (by dsimp [ui, uj]; omega))
        (Fin.lt_def.mpr (by dsimp [uj, uk]; omega))
        (Fin.lt_def.mpr (by dsimp [uk, ul]; omega)) ⟨?_, ?_, ?_⟩
      · rw [Fin.lt_def]; change (π' ui).val < (π' uk).val; split_ifs at h1 <;> omega
      · rw [Fin.lt_def]; change (π' uk).val < (π' uj).val; split_ifs at h2 <;> omega
      · rw [Fin.lt_def]; change (π' uk).val < (π' ul).val; split_ifs at h3 <;> omega
    · intro h a b c d hab hbc hcd ⟨hac, hcb, hcd'⟩
      let i : Fin n := ⟨a.val + 1, by have := a.isLt; dsimp [m] at *; omega⟩
      let j : Fin n := ⟨b.val + 1, by have := b.isLt; dsimp [m] at *; omega⟩
      let k : Fin n := ⟨c.val + 1, by have := c.isLt; dsimp [m] at *; omega⟩
      let l : Fin n := ⟨d.val + 1, by have := d.isLt; dsimp [m] at *; omega⟩
      refine h i j k l
        (Fin.lt_def.mpr (by dsimp [i, j]; have : a.val < b.val := hab; omega))
        (Fin.lt_def.mpr (by dsimp [j, k]; have : b.val < c.val := hbc; omega))
        (Fin.lt_def.mpr (by dsimp [k, l]; have : c.val < d.val := hcd; omega)) ⟨?_, ?_, ?_⟩
      · rw [Fin.lt_def]; dsimp [i, k]; rw [hrel a, hrel c]
        have : (π' a).val < (π' c).val := hac; split_ifs <;> omega
      · rw [Fin.lt_def]; dsimp [k, j]; rw [hrel c, hrel b]
        have : (π' c).val < (π' b).val := hcb; split_ifs <;> omega
      · rw [Fin.lt_def]; dsimp [k, l]; rw [hrel c, hrel d]
        have : (π' c).val < (π' d).val := hcd'; split_ifs <;> omega
  have h_sub : ∀ π : Equiv.Perm (Fin n),
      π ∈ cyclicAvoidsSlice n {perm1324, PatternPerm.perm1423} PatternPerm.perm213 3 →
      HasIncreasingPrefixBeforeTwo 3 π := fun π hπ ↦ by
    have hc2 := val_stdCyclePerm_three_slice_1324_1423 (by omega) hπ
    rcases mem_cyclicAvoidsSlice.mp hπ with ⟨hfin, _, _, hrval⟩
    refine ⟨(mem_cyclicAvoidsFinset.mp hfin).1, le_rfl, hrn_le, hrval, fun k hk1 hkr ↦ ?_⟩
    have hk_eq : k = 1 := by omega
    subst hk_eq; rw [hc2]; omega
  have heq_len : n - 3 + 1 = n - 2 := by omega
  let eCongr : Equiv.Perm (Fin (n - 3 + 1)) ≃ Equiv.Perm (Fin (n - 2)) :=
    Equiv.permCongr (finCongr heq_len)
  have h_congr_mem : ∀ ω : Equiv.Perm (Fin (n - 3 + 1)),
      ω ∈ cyclicAvoidsFinset (n - 3 + 1) {perm1324, PatternPerm.perm1423} PatternPerm.perm213 ↔
      eCongr ω ∈ cyclicAvoidsFinset (n - 2) {perm1324, PatternPerm.perm1423}
        PatternPerm.perm213 := fun ω ↦ by
    simp only [mem_cyclicAvoidsFinset]
    have heq_apply : ∀ (p : Equiv.Perm (Fin (n - 3 + 1))) (a : Fin (n - 2)),
        (eCongr p) a = Fin.cast heq_len (p (Fin.cast heq_len.symm a)) := fun _ _ ↦ rfl
    have heq_inv_apply : ∀ (p : Equiv.Perm (Fin (n - 3 + 1))) (a : Fin (n - 2)),
        (eCongr p)⁻¹ a = Fin.cast heq_len (p⁻¹ (Fin.cast heq_len.symm a)) := fun p a ↦ by
      apply (eCongr p).injective
      change (eCongr p) ((eCongr p).symm a) = _
      rw [(eCongr p).apply_symm_apply, heq_apply]
      simp
    have heq_zpow : ∀ (k : ℤ) (a : Fin (n - 2)),
        (eCongr ω ^ k) a = Fin.cast heq_len ((ω ^ k) (Fin.cast heq_len.symm a)) := fun k a ↦ by
      have heq_mul : ∀ (p : Equiv.Perm (Fin (n - 3 + 1))) (m : ℕ) (x : Fin (n - 2)),
          (eCongr p ^ m) x = Fin.cast heq_len ((p ^ m) (Fin.cast heq_len.symm x)) := fun p m x ↦ by
        induction m generalizing x with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, heq_apply]
          simp [pow_succ']
      cases k with
      | ofNat m => simpa using heq_mul ω m a
      | negSucc m =>
        simp only [zpow_negSucc]
        have h1 : (eCongr ω ^ (m + 1))⁻¹ = (eCongr ω)⁻¹ ^ (m + 1) :=
          (inv_pow (eCongr ω) (m + 1)).symm
        have h2 : (ω ^ (m + 1))⁻¹ = ω⁻¹ ^ (m + 1) := (inv_pow ω (m + 1)).symm
        have heq_inv_pow : ∀ (m : ℕ) (x : Fin (n - 2)),
            ((eCongr ω)⁻¹ ^ m) x =
              Fin.cast heq_len ((ω⁻¹ ^ m) (Fin.cast heq_len.symm x)) := fun m x ↦ by
          induction m generalizing x with
          | zero => simp
          | succ m ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih, heq_inv_apply]
            simp [pow_succ']
        rw [h1, h2, heq_inv_pow]
    have hcyc_iff : IsCyclicPerm ω ↔ IsCyclicPerm (eCongr ω) := by
      constructor
      · intro h a b
        obtain ⟨k, hk⟩ := h (Fin.cast heq_len.symm a) (Fin.cast heq_len.symm b)
        refine ⟨k, ?_⟩; rw [heq_zpow k a, hk]; simp
      · intro h a b
        obtain ⟨k, hk⟩ := h (Fin.cast heq_len a) (Fin.cast heq_len b)
        refine ⟨k, ?_⟩
        rw [heq_zpow k (Fin.cast heq_len a)] at hk
        have hval := congrArg Fin.val hk
        simpa using Fin.ext hval
    have hstd_eq : stdCyclePerm (eCongr ω) = eCongr (stdCyclePerm ω) := by
      by_cases hcyc : IsCyclicPerm ω
      · have hfix : (eCongr (stdCyclePerm ω)) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
          change Fin.cast heq_len (stdCyclePerm ω ⟨0, by omega⟩) = ⟨0, by omega⟩
          rw [stdCyclePerm_zero_apply]; rfl
        have hcyc_eq : permOfStdCycle (eCongr (stdCyclePerm ω)) = eCongr ω := by
          ext i
          obtain ⟨j, hj⟩ := (stdCyclePerm ω).surjective (Fin.cast heq_len.symm i)
          have hj' : (eCongr (stdCyclePerm ω)) (Fin.cast heq_len j) = i := by
            change Fin.cast heq_len
              (stdCyclePerm ω (Fin.cast heq_len.symm (Fin.cast heq_len j))) = i
            simp [hj]
          have hfin : finRotate (n - 2) (Fin.cast heq_len j) =
              Fin.cast heq_len (finRotate (n - 3 + 1) j) := by
            ext; by_cases hjl : j.val + 1 = n - 3 + 1
            · rw [finRotate_of_val_last hjl, finRotate_of_val_last (by dsimp; omega)]; rfl
            · have hlt : j.val + 1 < n - 3 + 1 := by have := j.isLt; omega
              rw [finRotate_of_val_lt hlt, finRotate_of_val_lt (by dsimp; omega)]; rfl
          have hstep1 : permOfStdCycle (eCongr (stdCyclePerm ω)) i =
              (eCongr (stdCyclePerm ω)) (finRotate (n - 2) (Fin.cast heq_len j)) := by
            rw [← hj', permOfStdCycle_def, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
            simp
          rw [hstep1, hfin]
          have h2 : (eCongr (stdCyclePerm ω)) (Fin.cast heq_len (finRotate (n - 3 + 1) j)) =
              Fin.cast heq_len (stdCyclePerm ω (finRotate (n - 3 + 1) j)) := by
            change Fin.cast heq_len (stdCyclePerm ω
              (Fin.cast heq_len.symm (Fin.cast heq_len (finRotate (n - 3 + 1) j)))) = _
            simp
          rw [h2, ← apply_stdCyclePerm hcyc, hj]
          rfl
        rw [← hcyc_eq, stdCyclePerm_permOfStdCycle _ (fun _ ↦ hfix)]
      · have hncyc' : ¬ IsCyclicPerm (eCongr ω) := fun hc ↦ hcyc (hcyc_iff.mpr hc)
        rw [stdCyclePerm_eq_one_of_not_isCyclicPerm hcyc,
          stdCyclePerm_eq_one_of_not_isCyclicPerm hncyc']
        ext i; rfl
    have hav_iff : ∀ (p : Equiv.Perm (Fin (n - 3 + 1))) (σ : PatternPerm),
        p.AvoidsPattern σ ↔ (eCongr p).AvoidsPattern σ := fun p σ ↦ by
      rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.avoidsPattern_iff, not_iff_not,
        Equiv.Perm.containsPattern_iff_exists_orderEmbedding,
        Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
      constructor
      · rintro ⟨e, he⟩
        have hsm : StrictMono (fun s ↦ Fin.cast heq_len (e s)) := fun s1 s2 h ↦ e.strictMono h
        refine ⟨OrderEmbedding.ofStrictMono _ hsm, (isOrderIsomorphic_def _ _).mpr fun s t ↦ ?_⟩
        have hiso := (isOrderIsomorphic_def _ _).mp he s t
        have hs : (eCongr p (Fin.cast heq_len (e s))).val = (p (e s)).val := by
          change (Fin.cast heq_len (p (Fin.cast heq_len.symm (Fin.cast heq_len (e s))))).val = _
          simp
        have ht : (eCongr p (Fin.cast heq_len (e t))).val = (p (e t)).val := by
          change (Fin.cast heq_len (p (Fin.cast heq_len.symm (Fin.cast heq_len (e t))))).val = _
          simp
        change (eCongr p (Fin.cast heq_len (e s))).val <
            (eCongr p (Fin.cast heq_len (e t))).val ↔ _
        rw [hs, ht]
        exact hiso
      · rintro ⟨e, he⟩
        have hsm : StrictMono (fun s ↦ Fin.cast heq_len.symm (e s)) := fun s1 s2 h ↦ e.strictMono h
        refine ⟨OrderEmbedding.ofStrictMono _ hsm, (isOrderIsomorphic_def _ _).mpr fun s t ↦ ?_⟩
        have hiso := (isOrderIsomorphic_def _ _).mp he s t
        have hs : (p (Fin.cast heq_len.symm (e s))).val = (eCongr p (e s)).val := by
          change _ = (Fin.cast heq_len (p (Fin.cast heq_len.symm (e s)))).val; rfl
        have ht : (p (Fin.cast heq_len.symm (e t))).val = (eCongr p (e t)).val := by
          change _ = (Fin.cast heq_len (p (Fin.cast heq_len.symm (e t)))).val; rfl
        change (p (Fin.cast heq_len.symm (e s))).val <
            (p (Fin.cast heq_len.symm (e t))).val ↔ _
        rw [hs, ht]
        exact hiso
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨hcyc_iff.mp h1, fun σ hσ ↦ (hav_iff ω σ).mp (h2 σ hσ), ?_⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨hcyc_iff.mpr h1, fun σ hσ ↦ (hav_iff ω σ).mpr (h2 σ hσ), ?_⟩⟩
    · rw [hstd_eq]; exact (hav_iff (stdCyclePerm ω) PatternPerm.perm213).mp h3
    · rw [hstd_eq] at h3; exact (hav_iff (stdCyclePerm ω) PatternPerm.perm213).mpr h3
  have hcard_m :
      (cyclicAvoidsSlice n {perm1324, PatternPerm.perm1423} PatternPerm.perm213 3).card =
        (cyclicAvoidsFinset (n - 3 + 1) {perm1324, PatternPerm.perm1423}
          PatternPerm.perm213).card := by
    refine Finset.card_bij (fun π hπ ↦ contractPrefixBeforeTwo (h_sub π hπ)) ?_ ?_ ?_
    · intro π hπ
      have hpref := h_sub π hπ
      rcases mem_cyclicAvoidsFinset.mp (mem_cyclicAvoidsSlice.mp hπ).1 with ⟨_, hav, h213⟩
      have hpair := (h_iff hpref).mpr
        ⟨hav perm1324 (by simp), hav PatternPerm.perm1423 (by simp)⟩
      refine mem_cyclicAvoidsFinset.mpr ⟨isCyclicPerm_contractPrefixBeforeTwo hpref,
        fun σ hσ ↦ ?_,
        (avoidsPattern_perm213_stdCyclePerm_contractPrefixBeforeTwo_iff hpref).mpr h213⟩
      rcases Finset.mem_insert.mp hσ with hσ1 | hσ2
      · rw [hσ1]; exact hpair.1
      · rw [Finset.mem_singleton.mp hσ2]; exact hpair.2
    · intro π1 hπ1 π2 hπ2 heq
      have h1 : expandPrefixBeforeTwo n 3 hr3 hrn_le (contractPrefixBeforeTwo (h_sub π1 hπ1)) =
          π1 := Subtype.mk_eq_mk.mp
            ((prefixBeforeTwoEquiv n 3 hr3 hrn_le).left_inv ⟨π1, h_sub π1 hπ1⟩)
      have h2 : expandPrefixBeforeTwo n 3 hr3 hrn_le (contractPrefixBeforeTwo (h_sub π2 hπ2)) =
          π2 := Subtype.mk_eq_mk.mp
            ((prefixBeforeTwoEquiv n 3 hr3 hrn_le).left_inv ⟨π2, h_sub π2 hπ2⟩)
      rw [← h1, ← h2, heq]
    · intro π' hπ'
      rcases mem_cyclicAvoidsFinset.mp hπ' with ⟨hcyc', hav', h213'⟩
      have hpref := hasIncreasingPrefixBeforeTwo_expandPrefixBeforeTwo hr3 hrn_le π'
      have hright : contractPrefixBeforeTwo hpref = π' :=
        Subtype.mk_eq_mk.mp ((prefixBeforeTwoEquiv n 3 hr3 hrn_le).right_inv ⟨π', hcyc'⟩)
      have hpair := (h_iff hpref).mp ⟨by rw [hright]; exact hav' perm1324 (by simp),
        by rw [hright]; exact hav' PatternPerm.perm1423 (by simp)⟩
      have h213 := (avoidsPattern_perm213_stdCyclePerm_contractPrefixBeforeTwo_iff hpref).mp
        (by rw [hright]; exact h213')
      refine ⟨expandPrefixBeforeTwo n 3 hr3 hrn_le π', ?_, hright⟩
      refine (mem_cyclicAvoidsSlice_of_bounds (by omega) hrn_le).mpr
        ⟨mem_cyclicAvoidsFinset.mpr ⟨hpref.1, fun σ hσ ↦ ?_, h213⟩, hpref.2.2.2.1⟩
      rcases Finset.mem_insert.mp hσ with hσ1 | hσ2
      · rw [hσ1]; exact hpair.1
      · rw [Finset.mem_singleton.mp hσ2]; exact hpair.2
  rw [hcard_m, cyclicAvoidsCount_def]
  exact Finset.card_bij (fun ω _ ↦ eCongr ω) (fun ω hω ↦ (h_congr_mem ω).mp hω)
    (fun _ _ _ _ h ↦ eCongr.injective h)
    (fun ω' hω' ↦ ⟨eCongr.symm ω', (h_congr_mem _).mpr (by simpa using hω'),
      eCongr.apply_symm_apply ω'⟩)

end Section4a

end Papers.arxiv_2505_02045
