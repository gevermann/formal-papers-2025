module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Lybitina
   Koene, Ilana Lavene, Lucy Martinez, Molly Oldham, "Pullback parking functions",
   arXiv:2503.17256v1, https://arxiv.org/abs/2503.17256 (American Journal of Combinatorics 4
   (2025), 1-22, DOI: https://doi.org/10.63151/amjc.v4i.21). Original paper copyright (c) 2025 The
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Sequential `(k, ℓ)`-Pullback Parking Protocol and Barrier Restriction Lemmas

This module formalizes the single-car `(k, ℓ)`-pullback parking step and sequential `(k, ℓ)`-
pullback parking protocol on `m` cars and `n` spots from `arXiv:2503.17256v1` under standard Lean
axioms, together with empty-spot barrier and subinterval restriction lemmas.

Preferences for `m` cars on `n` spots are modeled zero-indexed as `α : Fin m → Fin n` (where car
`c : Fin m` corresponds to car `c.1 + 1` and spot `s : Fin n` corresponds to spot `s.1 + 1`).

## Main declarations

* `Papers.arxiv_2503_17256.pullbackStep`: single-car `(k, ℓ)`-pullback step against an occupied
  spot set `occ : Finset (Fin n)`, together with backward, forward, and failure characterizations.
* `Papers.arxiv_2503_17256.pullbackStep_lt_barrier_iff`,
  `Papers.arxiv_2503_17256.pullbackStep_gt_barrier_iff`,
  `Papers.arxiv_2503_17256.pullbackStep_castLE_eq_some_iff`,
  `Papers.arxiv_2503_17256.barrierBlockEmb`,
  `Papers.arxiv_2503_17256.pullbackStep_barrierBlockEmb_succ_eq_some_iff`,
  `Papers.arxiv_2503_17256.rightSuffixEmb`,
  `Papers.arxiv_2503_17256.pullbackStep_rightSuffixEmb_succ_eq_some_iff`: empty-spot barrier and
  prefix/subinterval restriction lemmas for `pullbackStep`.
* `Papers.arxiv_2503_17256.pullbackPrefix`,
  `Papers.arxiv_2503_17256.pullbackPositions`,
  `Papers.arxiv_2503_17256.IsPullbackPF`,
  `Papers.arxiv_2503_17256.pullbackPF`,
  `Papers.arxiv_2503_17256.card_pullbackPF_zero`,
  `Papers.arxiv_2503_17256.card_pullbackPF_of_gt`: sequential `(k, ℓ)`-pullback parking positions
  and the finset `PF_{m,n}(k, ℓ)` of `(k, ℓ)`-pullback `(m, n)`-parking functions.

## Source correspondence

* `arXiv:2503.17256v1`, Section 1 (pp. 2–4): `(k, ℓ)`-pullback `(m, n)`-parking rule,
  `PF_{m,n}(k, ℓ)`, and boundary case `|PF_{m,n}(k, ℓ)| = 0` for `m > n`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17256

/-! ### Single-car `(k, ℓ)`-pullback step and barrier lemmas -/

/-- Single-car `(k, ℓ)`-pullback parking step on `n` spots with occupied set `occ` and preferred
spot `a`. The car parks at `a` if unoccupied, else checks up to `k` spots behind `a` from nearest
to farthest, else checks up to `ℓ` spots ahead of `a` from nearest to farthest. -/
def pullbackStep {n : ℕ} (k ℓ : ℕ) (occ : Finset (Fin n)) (a : Fin n) : Option (Fin n) :=
  let back := Finset.univ.filter fun s : Fin n ↦ s ∉ occ ∧ (a : ℕ) - k ≤ (s : ℕ) ∧ s ≤ a
  if hb : back.Nonempty then some (back.max' hb)
  else
    let fwd := Finset.univ.filter fun s : Fin n ↦ s ∉ occ ∧ a < s ∧ (s : ℕ) ≤ (a : ℕ) + ℓ
    if hf : fwd.Nonempty then some (fwd.min' hf) else none

/-- Definitional unfolding of `pullbackStep`. -/
theorem pullbackStep_def {n : ℕ} (k ℓ : ℕ) (occ : Finset (Fin n)) (a : Fin n) :
    pullbackStep k ℓ occ a =
      let back := Finset.univ.filter fun s : Fin n ↦ s ∉ occ ∧ (a : ℕ) - k ≤ (s : ℕ) ∧ s ≤ a
      if hb : back.Nonempty then some (back.max' hb)
      else
        let fwd := Finset.univ.filter fun s : Fin n ↦ s ∉ occ ∧ a < s ∧ (s : ℕ) ≤ (a : ℕ) + ℓ
        if hf : fwd.Nonempty then some (fwd.min' hf) else none := rfl

/-- If the preferred spot `a` is unoccupied, `pullbackStep` parks the car directly at `a`. -/
@[simp, grind =]
theorem pullbackStep_eq_some_of_notMem {n : ℕ} (k ℓ : ℕ) {occ : Finset (Fin n)} {a : Fin n}
    (ha : a ∉ occ) : pullbackStep k ℓ occ a = some a := by
  rw [pullbackStep_def]
  let back := Finset.univ.filter fun s : Fin n ↦ s ∉ occ ∧ (a : ℕ) - k ≤ (s : ℕ) ∧ s ≤ a
  have hmem : a ∈ back := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha, Nat.sub_le _ _, le_rfl⟩
  have hb : back.Nonempty := ⟨a, hmem⟩
  change (if hb' : back.Nonempty then some (back.max' hb') else _) = some a
  simp only [hb, ↓reduceDIte, Option.some.injEq]
  exact le_antisymm (Finset.max'_le back hb a fun s hs ↦ (Finset.mem_filter.mp hs).2.2.2)
    (Finset.le_max' back a hmem)

/-- Characterization of `pullbackStep k ℓ occ a = some s` when `s ≤ a` (parking at `a` or backing
up into `s`). -/
theorem pullbackStep_eq_some_iff_back {n : ℕ} {k ℓ : ℕ} {occ : Finset (Fin n)} {a s : Fin n}
    (hsa : s ≤ a) :
    pullbackStep k ℓ occ a = some s ↔
      s ∉ occ ∧ (a : ℕ) - k ≤ (s : ℕ) ∧ ∀ t : Fin n, s < t → t ≤ a → t ∈ occ := by
  rw [pullbackStep_def]
  let back := Finset.univ.filter fun t : Fin n ↦ t ∉ occ ∧ (a : ℕ) - k ≤ (t : ℕ) ∧ t ≤ a
  let fwd := Finset.univ.filter fun t : Fin n ↦ t ∉ occ ∧ a < t ∧ (t : ℕ) ≤ (a : ℕ) + ℓ
  change (if hb : back.Nonempty then some (back.max' hb)
    else if hf : fwd.Nonempty then some (fwd.min' hf) else none) = some s ↔ _
  constructor
  · intro h
    split_ifs at h with hb hf
    · injection h with hmax; subst hmax
      obtain ⟨_, hnot, hge, _⟩ := Finset.mem_filter.mp (Finset.max'_mem back hb)
      refine ⟨hnot, hge, fun t hst hta ↦ ?_⟩
      by_contra htocc
      exact not_lt_of_ge (Finset.le_max' back t (Finset.mem_filter.mpr
        ⟨Finset.mem_univ t, htocc, le_trans hge (le_of_lt hst), hta⟩)) hst
    · injection h with hmin; subst hmin
      exact absurd hsa (not_le_of_gt (Finset.mem_filter.mp (Finset.min'_mem fwd hf)).2.2.1)
  · rintro ⟨hsocc, hsge, hall⟩
    have hsmem : s ∈ back := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsocc, hsge, hsa⟩
    have hb : back.Nonempty := ⟨s, hsmem⟩
    simp only [hb, ↓reduceDIte, Option.some.injEq]
    refine le_antisymm (Finset.max'_le back hb s fun t ht ↦ ?_) (Finset.le_max' back s hsmem)
    obtain ⟨_, htocc, _, hta⟩ := Finset.mem_filter.mp ht
    by_contra hnotle
    exact htocc (hall t (lt_of_not_ge hnotle) hta)

/-- Characterization of `pullbackStep k ℓ occ a = some s` when `a < s` (pulling forward into
`s` after all spots in `[a - k, a]` are occupied). -/
theorem pullbackStep_eq_some_iff_fwd {n : ℕ} {k ℓ : ℕ} {occ : Finset (Fin n)} {a s : Fin n}
    (has : a < s) :
    pullbackStep k ℓ occ a = some s ↔
      s ∉ occ ∧ (s : ℕ) ≤ (a : ℕ) + ℓ ∧
        (∀ t : Fin n, (a : ℕ) - k ≤ (t : ℕ) → t ≤ a → t ∈ occ) ∧
        (∀ t : Fin n, a < t → t < s → t ∈ occ) := by
  rw [pullbackStep_def]
  let back := Finset.univ.filter fun t : Fin n ↦ t ∉ occ ∧ (a : ℕ) - k ≤ (t : ℕ) ∧ t ≤ a
  let fwd := Finset.univ.filter fun t : Fin n ↦ t ∉ occ ∧ a < t ∧ (t : ℕ) ≤ (a : ℕ) + ℓ
  change (if hb : back.Nonempty then some (back.max' hb)
    else if hf : fwd.Nonempty then some (fwd.min' hf) else none) = some s ↔ _
  constructor
  · intro h
    split_ifs at h with hb hf
    · injection h with hmax; subst hmax
      exact absurd has (not_lt_of_ge (Finset.mem_filter.mp (Finset.max'_mem back hb)).2.2.2)
    · injection h with hmin; subst hmin
      obtain ⟨_, hsocc, _, hsle⟩ := Finset.mem_filter.mp (Finset.min'_mem fwd hf)
      refine ⟨hsocc, hsle, fun t htge hta ↦ ?_, fun t hat hts ↦ ?_⟩
      · by_contra htocc
        exact hb ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, htocc, htge, hta⟩⟩
      · by_contra htocc
        exact not_lt_of_ge (Finset.min'_le fwd t (Finset.mem_filter.mpr
          ⟨Finset.mem_univ t, htocc, hat, le_trans (le_of_lt hts) hsle⟩)) hts
  · rintro ⟨hsocc, hsle, hback, hfwd⟩
    have hb : ¬ back.Nonempty := fun ⟨t, ht⟩ ↦
      let ⟨_, htocc, htge, hta⟩ := Finset.mem_filter.mp ht; htocc (hback t htge hta)
    have hsmem : s ∈ fwd := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsocc, has, hsle⟩
    have hf : fwd.Nonempty := ⟨s, hsmem⟩
    simp only [hb, hf, ↓reduceDIte, Option.some.injEq]
    refine le_antisymm (Finset.min'_le fwd s hsmem) (Finset.le_min' fwd hf s fun t ht ↦ ?_)
    obtain ⟨_, htocc, hat, _⟩ := Finset.mem_filter.mp ht
    by_contra hnotle
    exact htocc (hfwd t hat (lt_of_not_ge hnotle))

/-- Any spot returned by `pullbackStep` is previously unoccupied. -/
theorem pullbackStep_notMem {n : ℕ} {k ℓ : ℕ} {occ : Finset (Fin n)} {a s : Fin n}
    (h : pullbackStep k ℓ occ a = some s) : s ∉ occ := by
  rcases le_or_gt s a with hsa | has
  · exact ((pullbackStep_eq_some_iff_back hsa).mp h).1
  · exact ((pullbackStep_eq_some_iff_fwd has).mp h).1

/-- Any spot `s` returned by `pullbackStep k ℓ occ a` lies within `[a - k, a + ℓ]`. -/
theorem pullbackStep_bounds {n : ℕ} {k ℓ : ℕ} {occ : Finset (Fin n)} {a s : Fin n}
    (h : pullbackStep k ℓ occ a = some s) : (a : ℕ) - k ≤ (s : ℕ) ∧ (s : ℕ) ≤ (a : ℕ) + ℓ := by
  rcases le_or_gt s a with hsa | has
  · exact ⟨((pullbackStep_eq_some_iff_back hsa).mp h).2.1, le_trans hsa (Nat.le_add_right _ _)⟩
  · exact ⟨le_trans (Nat.sub_le _ _) (le_of_lt has), ((pullbackStep_eq_some_iff_fwd has).mp h).2.1⟩

/-- Characterization of when `pullbackStep` fails to park a car: every spot in `[a - k, a + ℓ]`
is already occupied. -/
theorem pullbackStep_eq_none_iff {n : ℕ} {k ℓ : ℕ} {occ : Finset (Fin n)} {a : Fin n} :
    pullbackStep k ℓ occ a = none ↔
      ∀ t : Fin n, (a : ℕ) - k ≤ (t : ℕ) → (t : ℕ) ≤ (a : ℕ) + ℓ → t ∈ occ := by
  rw [pullbackStep_def]
  let back := Finset.univ.filter fun t : Fin n ↦ t ∉ occ ∧ (a : ℕ) - k ≤ (t : ℕ) ∧ t ≤ a
  let fwd := Finset.univ.filter fun t : Fin n ↦ t ∉ occ ∧ a < t ∧ (t : ℕ) ≤ (a : ℕ) + ℓ
  change (if hb : back.Nonempty then some (back.max' hb)
    else if hf : fwd.Nonempty then some (fwd.min' hf) else none) = none ↔ _
  constructor
  · intro h t htge htle
    split_ifs at h with hb hf
    by_contra htocc
    rcases le_or_gt t a with hta | hat
    · exact hb ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, htocc, htge, hta⟩⟩
    · exact hf ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, htocc, hat, htle⟩⟩
  · intro hall
    have hb : ¬ back.Nonempty := fun ⟨t, ht⟩ ↦
      let ⟨_, htocc, htge, hta⟩ := Finset.mem_filter.mp ht
      htocc (hall t htge (le_trans hta (Nat.le_add_right _ _)))
    have hf : ¬ fwd.Nonempty := fun ⟨t, ht⟩ ↦
      let ⟨_, htocc, hat, htle⟩ := Finset.mem_filter.mp ht
      htocc (hall t (le_trans (Nat.sub_le _ _) (le_of_lt hat)) htle)
    simp only [hb, hf, ↓reduceDIte]

/-- Once the forward parameter `ℓ` is at least `n - 1`, increasing `ℓ` further does not change
`pullbackStep`. -/
theorem pullbackStep_eq_of_ge_ell {n : ℕ} (k : ℕ) {ℓ₁ ℓ₂ : ℕ} (h₁ : n - 1 ≤ ℓ₁)
    (h₂ : n - 1 ≤ ℓ₂) (occ : Finset (Fin n)) (a : Fin n) :
    pullbackStep k ℓ₁ occ a = pullbackStep k ℓ₂ occ a := by
  have hf_eq :
      (Finset.univ.filter fun s : Fin n ↦ s ∉ occ ∧ a < s ∧ (s : ℕ) ≤ (a : ℕ) + ℓ₁) =
        Finset.univ.filter fun s : Fin n ↦ s ∉ occ ∧ a < s ∧ (s : ℕ) ≤ (a : ℕ) + ℓ₂ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, show (s : ℕ) ≤ (a : ℕ) + ℓ₁ by omega,
      show (s : ℕ) ≤ (a : ℕ) + ℓ₂ by omega]
  simp only [pullbackStep_def, hf_eq]

/-- Once the backward parameter `k` is at least `n - 1`, increasing `k` further does not change
`pullbackStep`. -/
theorem pullbackStep_eq_of_ge_k {n : ℕ} {k₁ k₂ : ℕ} (ℓ : ℕ) (h₁ : n - 1 ≤ k₁)
    (h₂ : n - 1 ≤ k₂) (occ : Finset (Fin n)) (a : Fin n) :
    pullbackStep k₁ ℓ occ a = pullbackStep k₂ ℓ occ a := by
  have hb_eq :
      (Finset.univ.filter fun s : Fin n ↦ s ∉ occ ∧ (a : ℕ) - k₁ ≤ (s : ℕ) ∧ s ≤ a) =
        Finset.univ.filter fun s : Fin n ↦ s ∉ occ ∧ (a : ℕ) - k₂ ≤ (s : ℕ) ∧ s ≤ a := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, show (a : ℕ) - k₁ ≤ (s : ℕ) by omega,
      show (a : ℕ) - k₂ ≤ (s : ℕ) by omega]
  simp only [pullbackStep_def, hb_eq]

/-- **Empty-spot barrier (left)**: if `b ∉ occ` remains unoccupied after `a` parks at `s ≠ b`,
then `a < b` if and only if `s < b`. -/
theorem pullbackStep_lt_barrier_iff {n : ℕ} {k ℓ : ℕ} {occ : Finset (Fin n)} {a s b : Fin n}
    (hb : b ∉ occ) (h : pullbackStep k ℓ occ a = some s) (hne : s ≠ b) :
    a < b ↔ s < b := by
  constructor
  · intro hab
    rcases lt_trichotomy s b with hsb | rfl | hbs
    · exact hsb
    · exact absurd rfl hne
    · have has : a < s := hab.trans hbs
      exact absurd (((pullbackStep_eq_some_iff_fwd has).mp h).2.2.2 b hab hbs) hb
  · intro hsb
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hab
    · rw [pullbackStep_eq_some_of_notMem k ℓ hb] at h
      injection h with hsb'
      exact absurd hsb'.symm hne
    · have hsa : s ≤ a := le_of_lt (hsb.trans hba)
      exact absurd (((pullbackStep_eq_some_iff_back hsa).mp h).2.2 b hsb (le_of_lt hba)) hb

/-- **Empty-spot barrier (right)**: if `b ∉ occ` remains unoccupied after `a` parks at `s ≠ b`,
then `b < a` if and only if `b < s`. -/
theorem pullbackStep_gt_barrier_iff {n : ℕ} {k ℓ : ℕ} {occ : Finset (Fin n)} {a s b : Fin n}
    (hb : b ∉ occ) (h : pullbackStep k ℓ occ a = some s) (hne : s ≠ b) :
    b < a ↔ b < s := by
  have hlt := pullbackStep_lt_barrier_iff hb h hne
  have hne_ab : a ≠ b := by
    rintro rfl
    rw [pullbackStep_eq_some_of_notMem k ℓ hb] at h
    injection h with hs
    exact hne hs.symm
  constructor
  · intro hba
    rcases lt_trichotomy s b with hsb | rfl | hbs
    · exact absurd (hlt.mpr hsb) (not_lt_of_gt hba)
    · exact absurd rfl hne
    · exact hbs
  · intro hbs
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact absurd (hlt.mp hab) (not_lt_of_gt hbs)
    · exact absurd rfl hne_ab
    · exact hba

/-- **Left-prefix restriction of `pullbackStep`**: for any prefix length `m ≤ n` and `a s : Fin m`,
`a.castLE hmn` parks at `s.castLE hmn` on `Fin n` if and only if `a` parks at `s` on `Fin m`
against the preimage of `occ`. -/
theorem pullbackStep_castLE_eq_some_iff {m n : ℕ} (hmn : m ≤ n) (k ℓ : ℕ)
    (occ : Finset (Fin n)) (a s : Fin m) :
    pullbackStep k ℓ occ (Fin.castLE hmn a) = some (Fin.castLE hmn s) ↔
      pullbackStep k ℓ (occ.preimage (Fin.castLE hmn) (Fin.castLE_injective hmn).injOn) a =
        some s := by
  rcases le_or_gt s a with hsa | has
  · have hsa' : Fin.castLE hmn s ≤ Fin.castLE hmn a := hsa
    rw [pullbackStep_eq_some_iff_back hsa', pullbackStep_eq_some_iff_back hsa]
    simp only [Finset.mem_preimage, Fin.val_castLE]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h t hst hta ↦ h (Fin.castLE hmn t) hst hta, fun h t hst hta ↦ ?_⟩
    have htlt : (t : ℕ) < m := lt_of_le_of_lt hta a.2
    exact h ⟨t.1, htlt⟩ hst hta
  · have has' : Fin.castLE hmn a < Fin.castLE hmn s := has
    rw [pullbackStep_eq_some_iff_fwd has', pullbackStep_eq_some_iff_fwd has]
    simp only [Finset.mem_preimage, Fin.val_castLE]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun ⟨hb, hf⟩ ↦ ⟨?_, ?_⟩, fun ⟨hb, hf⟩ ↦ ⟨?_, ?_⟩⟩
    · intro t htge hta
      exact hb (Fin.castLE hmn t) htge hta
    · intro t hat hts
      exact hf (Fin.castLE hmn t) hat hts
    · intro t htge hta
      have htlt : (t : ℕ) < m := lt_of_le_of_lt hta a.2
      exact hb ⟨t.1, htlt⟩ htge hta
    · intro t hat hts
      have htlt : (t : ℕ) < m := lt_trans hts s.2
      exact hf ⟨t.1, htlt⟩ hat hts

/-- Order embedding shifting `Fin (r + 1)` to the contiguous block `{b, b + 1, …, b + r}` inside
`Fin n`, mapping `0` to the barrier spot `b` and `u.succ` to `b + 1 + u`. -/
def barrierBlockEmb {n : ℕ} (b : Fin n) {r : ℕ} (hbr : (b : ℕ) + r < n) : Fin (r + 1) ↪ Fin n where
  toFun x := ⟨(b : ℕ) + (x : ℕ), by omega⟩
  inj' x₁ x₂ h := by
    have hv := congrArg Fin.val h
    exact Fin.ext (by dsimp at hv; omega)

@[simp, grind =]
theorem coe_barrierBlockEmb {n : ℕ} (b : Fin n) {r : ℕ} (hbr : (b : ℕ) + r < n)
    (x : Fin (r + 1)) : ((barrierBlockEmb b hbr x : Fin n) : ℕ) = (b : ℕ) + (x : ℕ) :=
  rfl

@[simp, grind =]
theorem barrierBlockEmb_zero {n : ℕ} (b : Fin n) {r : ℕ} (hbr : (b : ℕ) + r < n) :
    barrierBlockEmb b hbr 0 = b := by
  ext; simp

/-- **Right-subinterval restriction of `pullbackStep` across an empty barrier `b ∉ occ`**:
for any block `{b, b + 1, …, b + r}` inside `Fin n` with `b ∉ occ` and `u v : Fin r`,
`b + 1 + u` parks at `b + 1 + v` on `Fin n` if and only if `u.succ` parks at `v.succ` on
`Fin (r + 1)` (where `0` represents the empty barrier spot `b`). -/
theorem pullbackStep_barrierBlockEmb_succ_eq_some_iff {n : ℕ} {b : Fin n} {r : ℕ}
    (hbr : (b : ℕ) + r < n) (k ℓ : ℕ) {occ : Finset (Fin n)} (hb : b ∉ occ) (u v : Fin r) :
    pullbackStep k ℓ occ (barrierBlockEmb b hbr u.succ) =
        some (barrierBlockEmb b hbr v.succ) ↔
      pullbackStep k ℓ
        (occ.preimage (barrierBlockEmb b hbr) (barrierBlockEmb b hbr).injective.injOn)
        u.succ = some v.succ := by
  rcases le_or_gt v u with hvu | huv
  · have hvu_succ : v.succ ≤ u.succ := Fin.succ_le_succ_iff.mpr hvu
    have hvu_emb : barrierBlockEmb b hbr v.succ ≤ barrierBlockEmb b hbr u.succ := by
      simp only [Fin.le_def, coe_barrierBlockEmb, Fin.val_succ]; omega
    rw [pullbackStep_eq_some_iff_back hvu_emb, pullbackStep_eq_some_iff_back hvu_succ]
    simp only [Finset.mem_preimage, coe_barrierBlockEmb, Fin.val_succ]
    constructor
    · rintro ⟨hv_not, hge, hall⟩
      refine ⟨hv_not, by omega, fun w hvw hwu ↦ hall (barrierBlockEmb b hbr w) ?_ ?_⟩
      · simp only [Fin.lt_def, coe_barrierBlockEmb, Fin.val_succ] at hvw ⊢; omega
      · simp only [Fin.le_def, coe_barrierBlockEmb, Fin.val_succ] at hwu ⊢; omega
    · rintro ⟨hv_not, hge, hall⟩
      refine ⟨hv_not, by omega, fun t hvt htu ↦ ?_⟩
      simp only [Fin.lt_def, Fin.le_def, coe_barrierBlockEmb, Fin.val_succ] at hvt htu
      let w : Fin (r + 1) := ⟨(t : ℕ) - (b : ℕ), by omega⟩
      have hw : barrierBlockEmb b hbr w = t := by ext; simp [w]; omega
      rw [← hw]
      exact hall w (Fin.lt_def.mpr (by dsimp [w]; omega)) (Fin.le_def.mpr (by dsimp [w]; omega))
  · have huv_succ : u.succ < v.succ := Fin.succ_lt_succ_iff.mpr huv
    have huv_emb : barrierBlockEmb b hbr u.succ < barrierBlockEmb b hbr v.succ := by
      simp only [Fin.lt_def, coe_barrierBlockEmb, Fin.val_succ]; omega
    rw [pullbackStep_eq_some_iff_fwd huv_emb, pullbackStep_eq_some_iff_fwd huv_succ]
    simp only [Finset.mem_preimage, coe_barrierBlockEmb, Fin.val_succ]
    constructor
    · rintro ⟨hv_not, hle, hback, hfwd⟩
      refine ⟨hv_not, by omega, fun w hwge hwu ↦ ?_, fun w huw hwv ↦ ?_⟩
      · refine hback (barrierBlockEmb b hbr w) ?_ ?_
        · simp only [coe_barrierBlockEmb]; omega
        · simp only [Fin.le_def, coe_barrierBlockEmb, Fin.val_succ] at hwu ⊢; omega
      · refine hfwd (barrierBlockEmb b hbr w) ?_ ?_
        · simp only [Fin.lt_def, coe_barrierBlockEmb, Fin.val_succ] at huw ⊢; omega
        · simp only [Fin.lt_def, coe_barrierBlockEmb, Fin.val_succ] at hwv ⊢; omega
    · rintro ⟨hv_not, hle, hback, hfwd⟩
      have hk_lt : k ≤ (u : ℕ) := by
        by_contra hnot
        have h0 : (u : ℕ) + 1 - k ≤ ((0 : Fin (r + 1)) : ℕ) := by simp; omega
        have h0mem := hback 0 h0 (Fin.zero_le _)
        rw [barrierBlockEmb_zero] at h0mem
        exact hb h0mem
      refine ⟨hv_not, by omega, fun t htge htu ↦ ?_, fun t hut htv ↦ ?_⟩
      · simp only [Fin.le_def, coe_barrierBlockEmb, Fin.val_succ] at htu
        let w : Fin (r + 1) := ⟨(t : ℕ) - (b : ℕ), by omega⟩
        have hw : barrierBlockEmb b hbr w = t := by ext; simp [w]; omega
        rw [← hw]
        exact hback w (by dsimp [w]; omega) (Fin.le_def.mpr (by dsimp [w]; omega))
      · simp only [Fin.lt_def, coe_barrierBlockEmb, Fin.val_succ] at hut htv
        let w : Fin (r + 1) := ⟨(t : ℕ) - (b : ℕ), by omega⟩
        have hw : barrierBlockEmb b hbr w = t := by ext; simp [w]; omega
        rw [← hw]
        exact hfwd w (Fin.lt_def.mpr (by dsimp [w]; omega))
          (Fin.lt_def.mpr (by dsimp [w]; omega))

/-- Specialization of `barrierBlockEmb` to the full right suffix `{b, b + 1, …, n - 1}` of
`Fin n`. -/
def rightSuffixEmb {n : ℕ} (b : Fin n) : Fin ((n - 1 - (b : ℕ)) + 1) ↪ Fin n :=
  barrierBlockEmb b (by omega)

@[simp, grind =]
theorem coe_rightSuffixEmb {n : ℕ} (b : Fin n) (x : Fin ((n - 1 - (b : ℕ)) + 1)) :
    ((rightSuffixEmb b x : Fin n) : ℕ) = (b : ℕ) + (x : ℕ) :=
  rfl

@[simp, grind =]
theorem rightSuffixEmb_zero {n : ℕ} (b : Fin n) : rightSuffixEmb b 0 = b :=
  barrierBlockEmb_zero b _

/-- **Right-suffix restriction of `pullbackStep` across an empty barrier `b ∉ occ`**:
for `a s : Fin (n - 1 - b.1)`, `b + 1 + a` parks at `b + 1 + s` on `Fin n` if and only if
`a.succ` parks at `s.succ` on `Fin ((n - 1 - b.1) + 1)` (where `0` represents the empty barrier
spot `b`). -/
theorem pullbackStep_rightSuffixEmb_succ_eq_some_iff {n : ℕ} {b : Fin n} (k ℓ : ℕ)
    {occ : Finset (Fin n)} (hb : b ∉ occ) (a s : Fin (n - 1 - (b : ℕ))) :
    pullbackStep k ℓ occ (rightSuffixEmb b a.succ) = some (rightSuffixEmb b s.succ) ↔
      pullbackStep k ℓ (occ.preimage (rightSuffixEmb b) (rightSuffixEmb b).injective.injOn)
        a.succ = some s.succ :=
  pullbackStep_barrierBlockEmb_succ_eq_some_iff (by omega) k ℓ hb a s

/-! ### Sequential `(k, ℓ)`-pullback protocol and parking functions -/

/-- Sequential `(k, ℓ)`-pullback parking positions for the first `t ≤ m` cars of `α`,
terminating immediately with `none` if any car fails to park. -/
def pullbackPrefix {m n : ℕ} (k ℓ : ℕ) (α : Fin m → Fin n) :
    (t : ℕ) → t ≤ m → Option (Fin t → Fin n)
  | 0, _ => some Fin.elim0
  | t + 1, ht =>
    match pullbackPrefix k ℓ α t (Nat.le_of_succ_le ht) with
    | none => none
    | some prev =>
      match pullbackStep k ℓ (Finset.univ.image prev) (α ⟨t, ht⟩) with
      | none => none
      | some s => some (Fin.snoc prev s)

@[simp, grind =]
theorem pullbackPrefix_zero {m n : ℕ} (k ℓ : ℕ) (α : Fin m → Fin n) (h₀ : 0 ≤ m) :
    pullbackPrefix k ℓ α 0 h₀ = some Fin.elim0 :=
  rfl

/-- Unfolding step for `pullbackPrefix` on `t + 1` cars. -/
theorem pullbackPrefix_succ {m n : ℕ} (k ℓ : ℕ) (α : Fin m → Fin n) (t : ℕ) (ht : t + 1 ≤ m) :
    pullbackPrefix k ℓ α (t + 1) ht =
      match pullbackPrefix k ℓ α t (Nat.le_of_succ_le ht) with
      | none => none
      | some prev =>
        match pullbackStep k ℓ (Finset.univ.image prev) (α ⟨t, ht⟩) with
        | none => none
        | some s => some (Fin.snoc prev s) :=
  rfl

private theorem filter_lt_castSucc_image_snoc {t n : ℕ} (prev : Fin t → Fin n) (s : Fin n)
    (j : Fin t) :
    (Finset.univ.filter (· < j.castSucc)).image (Fin.snoc prev s) =
      (Finset.univ.filter (· < j)).image prev := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, huj, rfl⟩
    have hut : (u : ℕ) < t := lt_trans huj j.2
    let v : Fin t := ⟨u.1, hut⟩
    have huv : u = v.castSucc := by ext; rfl
    rw [huv, Fin.snoc_castSucc]
    exact ⟨v, huj, rfl⟩
  · rintro ⟨v, hvj, rfl⟩
    exact ⟨v.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hvj, Fin.snoc_castSucc _ _ _⟩

private theorem filter_lt_last_image_snoc {t n : ℕ} (prev : Fin t → Fin n) (s : Fin n) :
    (Finset.univ.filter (· < Fin.last t)).image (Fin.snoc prev s) = Finset.univ.image prev := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hul, rfl⟩
    have hut : (u : ℕ) < t := hul
    let v : Fin t := ⟨u.1, hut⟩
    have huv : u = v.castSucc := by ext; rfl
    rw [huv, Fin.snoc_castSucc]
    exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v.castSucc, Fin.castSucc_lt_last v, Fin.snoc_castSucc _ _ _⟩

/-- Characterization of `pullbackPrefix k ℓ α t ht = some pos` by the car-by-car `(k, ℓ)`-pullback
step against the spots occupied by earlier cars. -/
theorem pullbackPrefix_eq_some_iff {m n : ℕ} {k ℓ : ℕ} {α : Fin m → Fin n}
    {t : ℕ} (ht : t ≤ m) {pos : Fin t → Fin n} :
    pullbackPrefix k ℓ α t ht = some pos ↔
      ∀ i : Fin t,
        pullbackStep k ℓ ((Finset.univ.filter (· < i)).image pos) (α (Fin.castLE ht i)) =
          some (pos i) := by
  induction t with
  | zero =>
    simp only [pullbackPrefix_zero, Option.some.injEq]
    exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ Subsingleton.elim _ _⟩
  | succ t ih =>
    rw [pullbackPrefix_succ]
    constructor
    · intro h
      cases hp : pullbackPrefix k ℓ α t (Nat.le_of_succ_le ht) with
      | none => simp [hp] at h
      | some prev =>
        simp only [hp] at h
        cases hs : pullbackStep k ℓ (Finset.univ.image prev) (α ⟨t, ht⟩) with
        | none => simp [hs] at h
        | some s =>
          simp only [hs, Option.some.injEq] at h
          subst h
          have hprev := (ih (Nat.le_of_succ_le ht)).mp hp
          intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · rw [filter_lt_last_image_snoc, Fin.snoc_last]
            have hcast : Fin.castLE ht (Fin.last t) = ⟨t, ht⟩ := by ext; rfl
            rw [hcast]
            exact hs
          · rw [filter_lt_castSucc_image_snoc, Fin.snoc_castSucc]
            have hcast : Fin.castLE ht j.castSucc = Fin.castLE (Nat.le_of_succ_le ht) j := by
              ext; rfl
            rw [hcast]
            exact hprev j
    · intro hall
      let prev : Fin t → Fin n := fun j ↦ pos j.castSucc
      let s : Fin n := pos (Fin.last t)
      have hsnoc : Fin.snoc prev s = pos := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [s]
        · simp [prev]
      rw [← hsnoc] at hall
      have hprev : pullbackPrefix k ℓ α t (Nat.le_of_succ_le ht) = some prev := by
        refine (ih (Nat.le_of_succ_le ht)).mpr fun j ↦ ?_
        have hj := hall j.castSucc
        rw [filter_lt_castSucc_image_snoc, Fin.snoc_castSucc] at hj
        have hcast : Fin.castLE ht j.castSucc = Fin.castLE (Nat.le_of_succ_le ht) j := by ext; rfl
        rwa [hcast] at hj
      have hlast := hall (Fin.last t)
      rw [filter_lt_last_image_snoc, Fin.snoc_last] at hlast
      have hcast : Fin.castLE ht (Fin.last t) = ⟨t, ht⟩ := by ext; rfl
      rw [hcast] at hlast
      simp [hprev, hlast, hsnoc]

/-- Final parking position map `pos : Fin m → Fin n` of all `m` cars under the `(k, ℓ)`-pullback
parking rule, or `none` if some car fails to park. -/
def pullbackPositions {m n : ℕ} (k ℓ : ℕ) (α : Fin m → Fin n) : Option (Fin m → Fin n) :=
  pullbackPrefix k ℓ α m le_rfl

/-- Definitional unfolding of `pullbackPositions`. -/
theorem pullbackPositions_def {m n : ℕ} (k ℓ : ℕ) (α : Fin m → Fin n) :
    pullbackPositions k ℓ α = pullbackPrefix k ℓ α m le_rfl :=
  rfl

/-- Global characterization of `pullbackPositions k ℓ α = some pos`: each car `c : Fin m` parks at
`pos c` under `pullbackStep` against the spots occupied by strictly earlier cars. -/
theorem pullbackPositions_eq_some_iff {m n : ℕ} {k ℓ : ℕ} {α : Fin m → Fin n}
    {pos : Fin m → Fin n} :
    pullbackPositions k ℓ α = some pos ↔
      ∀ c : Fin m,
        pullbackStep k ℓ ((Finset.univ.filter (· < c)).image pos) (α c) = some (pos c) := by
  simpa [pullbackPositions_def] using pullbackPrefix_eq_some_iff (pos := pos) le_rfl

/-- Whenever the first `t` cars succeed in parking, their parked positions `pos : Fin t → Fin n`
are pairwise distinct. -/
theorem injective_of_pullbackPrefix_eq_some {m n : ℕ} {k ℓ : ℕ} {α : Fin m → Fin n}
    {t : ℕ} {ht : t ≤ m} {pos : Fin t → Fin n} (h : pullbackPrefix k ℓ α t ht = some pos) :
    Function.Injective pos := by
  have hall := (pullbackPrefix_eq_some_iff ht).mp h
  intro c₁ c₂ heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnot := pullbackStep_notMem (hall c₂)
    exact hnot (Finset.mem_image.mpr ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, heq⟩)
  · have hnot := pullbackStep_notMem (hall c₁)
    exact hnot (Finset.mem_image.mpr
      ⟨c₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, heq.symm⟩)

/-- Whenever all cars succeed in parking, their parked positions `pos : Fin m → Fin n` are
pairwise distinct. -/
theorem injective_of_pullbackPositions_eq_some {m n : ℕ} {k ℓ : ℕ} {α : Fin m → Fin n}
    {pos : Fin m → Fin n} (h : pullbackPositions k ℓ α = some pos) :
    Function.Injective pos :=
  injective_of_pullbackPrefix_eq_some h

/-- Once `n - 1 ≤ ℓ`, `pullbackPositions k ℓ` is independent of `ℓ`. -/
theorem pullbackPositions_eq_of_ge_ell {m n : ℕ} (k : ℕ) {ℓ₁ ℓ₂ : ℕ} (h₁ : n - 1 ≤ ℓ₁)
    (h₂ : n - 1 ≤ ℓ₂) (α : Fin m → Fin n) :
    pullbackPositions k ℓ₁ α = pullbackPositions k ℓ₂ α := by
  suffices ∀ (t : ℕ) (ht : t ≤ m),
      pullbackPrefix k ℓ₁ α t ht = pullbackPrefix k ℓ₂ α t ht from this m le_rfl
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [pullbackPrefix_succ, pullbackPrefix_succ, ih (Nat.le_of_succ_le ht)]
    cases pullbackPrefix k ℓ₂ α t (Nat.le_of_succ_le ht) with
    | none => rfl
    | some prev => dsimp only; rw [pullbackStep_eq_of_ge_ell k h₁ h₂]

/-- A preference tuple `α : Fin m → Fin n` is a `(k, ℓ)`-pullback `(m, n)`-parking function if all
`m` cars park successfully under the `(k, ℓ)`-pullback parking rule. -/
def IsPullbackPF {m n : ℕ} (k ℓ : ℕ) (α : Fin m → Fin n) : Prop :=
  (pullbackPositions k ℓ α).isSome

/-- Definitional unfolding of `IsPullbackPF`. -/
theorem isPullbackPF_def {m n : ℕ} (k ℓ : ℕ) (α : Fin m → Fin n) :
    IsPullbackPF k ℓ α = ((pullbackPositions k ℓ α).isSome = true) :=
  rfl

/-- Characterization of `IsPullbackPF` via existence of a position map. -/
@[simp, grind =]
theorem isPullbackPF_iff {m n : ℕ} {k ℓ : ℕ} {α : Fin m → Fin n} :
    IsPullbackPF k ℓ α ↔ ∃ pos : Fin m → Fin n, pullbackPositions k ℓ α = some pos :=
  Option.isSome_iff_exists

/-- Decidability instance for `IsPullbackPF`. -/
instance instDecidableIsPullbackPF {m n : ℕ} (k ℓ : ℕ) (α : Fin m → Fin n) :
    Decidable (IsPullbackPF k ℓ α) :=
  inferInstanceAs (Decidable ((pullbackPositions k ℓ α).isSome = true))

/-- The finset `PF_{m,n}(k, ℓ)` of all `(k, ℓ)`-pullback `(m, n)`-parking functions. -/
def pullbackPF (m n k ℓ : ℕ) : Finset (Fin m → Fin n) :=
  Finset.univ.filter (IsPullbackPF k ℓ)

/-- Definitional unfolding of `pullbackPF`. -/
theorem pullbackPF_def (m n k ℓ : ℕ) :
    pullbackPF m n k ℓ = Finset.univ.filter (IsPullbackPF k ℓ) :=
  rfl

@[simp, grind =]
theorem mem_pullbackPF {m n k ℓ : ℕ} {α : Fin m → Fin n} :
    α ∈ pullbackPF m n k ℓ ↔ IsPullbackPF k ℓ α := by
  simp [pullbackPF_def]

/-- Once `n - 1 ≤ ℓ`, `pullbackPF m n k ℓ` is independent of `ℓ`. -/
theorem pullbackPF_eq_of_ge_ell {m n : ℕ} (k : ℕ) {ℓ₁ ℓ₂ : ℕ} (h₁ : n - 1 ≤ ℓ₁)
    (h₂ : n - 1 ≤ ℓ₂) : pullbackPF m n k ℓ₁ = pullbackPF m n k ℓ₂ := by
  ext α
  simp only [mem_pullbackPF, isPullbackPF_iff, pullbackPositions_eq_of_ge_ell k h₁ h₂]

/-- With `0` cars, the unique empty tuple is a `(k, ℓ)`-pullback parking function. -/
@[simp, grind =]
theorem card_pullbackPF_zero (n k ℓ : ℕ) : (pullbackPF 0 n k ℓ).card = 1 := by
  have heq : pullbackPF 0 n k ℓ = Finset.univ := by
    ext α
    simp [pullbackPF_def, IsPullbackPF, pullbackPositions_def]
  rw [heq, Finset.card_univ, Fintype.card_pi]
  simp

/-- When there are strictly more cars than spots (`n < m`), no preference tuple allows all cars to
park, so `|PF_{m,n}(k, ℓ)| = 0`. -/
theorem card_pullbackPF_of_gt {m n : ℕ} (k ℓ : ℕ) (h : n < m) :
    (pullbackPF m n k ℓ).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro α hα
  obtain ⟨pos, hpos⟩ := isPullbackPF_iff.mp (mem_pullbackPF.mp hα)
  have hinj := injective_of_pullbackPositions_eq_some hpos
  have hle : Fintype.card (Fin m) ≤ Fintype.card (Fin n) := Fintype.card_le_of_injective pos hinj
  simp only [Fintype.card_fin] at hle
  omega

end Papers.arxiv_2503_17256
