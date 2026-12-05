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

public import PaperLib.Combinatorics.PermutationPattern.StackSort
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Interval

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Layered Permutations and $\{231, 312\}$-Avoidance

Characterization of $\mathrm{Av}_n(231, 312)$ as layered permutations (Figure 4 of
`arXiv:2505.18295`, DMTCS vol. 28:1, 2026), enumeration $|\mathrm{Av}_n(231, 312)| = 2^{n-1}$
for all $n \ge 1$, and layer-index properties of first and last decreasing layers.

## Main declarations

- `Papers.arxiv_2505_18295.avoids231And312`, `Papers.arxiv_2505_18295.mem_avoids231And312`:
  the permutation class $\mathrm{Av}_n(231, 312)$.
- `Papers.arxiv_2505_18295.IsLayered`,
  `Papers.arxiv_2505_18295.mem_avoids231And312_iff_isLayered`,
  `Papers.arxiv_2505_18295.card_avoids231And312`:
  characterization as layered permutations and enumeration $2^{n-1}$.
- `Papers.arxiv_2505_18295.firstLayerLen`, `Papers.arxiv_2505_18295.lastLayerLen`:
  lengths of the first and last decreasing layers and their index/value characterizations.

## Source correspondence

Corresponds to the layered-permutation characterization in Section 4 and Figure 4 of
`0-1-trees_final.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_18295

/-- The finite set $\mathrm{Av}_n(231, 312)$ of permutations of `Fin n` avoiding both `231` and
`312`. -/
def avoids231And312 (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun ω ↦
    ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm312

@[simp, grind =]
theorem mem_avoids231And312 {n : ℕ} {ω : Equiv.Perm (Fin n)} :
    ω ∈ avoids231And312 n ↔
      ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm312 := by
  simp [avoids231And312]

section LayeredPermutations

/-- A permutation `ω : Equiv.Perm (Fin n)` is *layered* if whenever `a < b` form an inversion
(`ω b < ω a`), every intermediate position `c` (`a ≤ c ≤ b`) satisfies `ω b ≤ ω c ≤ ω a`, and
every later position `d` (`b < d`) satisfies either `ω d < ω b` (continuing the same decreasing
layer) or `ω a < ω d` (belonging to a strictly higher later layer). -/
def IsLayered {n : ℕ} (ω : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b : Fin n, a < b → ω b < ω a →
    (∀ c : Fin n, a ≤ c → c ≤ b → ω b ≤ ω c ∧ ω c ≤ ω a) ∧
    (∀ d : Fin n, b < d → ω d < ω b ∨ ω a < ω d)

theorem isLayered_def {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    IsLayered ω ↔
      ∀ a b : Fin n, a < b → ω b < ω a →
        (∀ c : Fin n, a ≤ c → c ≤ b → ω b ≤ ω c ∧ ω c ≤ ω a) ∧
        (∀ d : Fin n, b < d → ω d < ω b ∨ ω a < ω d) :=
  Iff.rfl

/-- A permutation avoids `231` and `312` if and only if it is layered (Figure 4). -/
theorem mem_avoids231And312_iff_isLayered {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω ∈ avoids231And312 n ↔ IsLayered ω := by
  rw [mem_avoids231And312, Equiv.Perm.avoidsPattern_perm231_iff,
    Equiv.Perm.avoidsPattern_perm312_iff, isLayered_def]
  constructor
  · rintro ⟨h231, h312⟩ a b hab hba
    refine ⟨fun c hac hcb ↦ ⟨?_, ?_⟩, fun d hbd ↦ ?_⟩
    · rcases eq_or_lt_of_le hcb with rfl | hcb'
      · exact le_rfl
      · rcases eq_or_lt_of_le hac with rfl | hac'
        · exact hba.le
        · by_contra hnot; exact h312 a c b hac' hcb' ⟨lt_of_not_ge hnot, hba⟩
    · rcases eq_or_lt_of_le hac with rfl | hac'
      · exact le_rfl
      · rcases eq_or_lt_of_le hcb with rfl | hcb'
        · exact hba.le
        · by_contra hnot; exact h231 a c b hac' hcb' ⟨hba, lt_of_not_ge hnot⟩
    · have hda : ω d ≠ ω a := fun h ↦ (hab.trans hbd).ne' (ω.injective h)
      have hdb : ω d ≠ ω b := fun h ↦ hbd.ne' (ω.injective h)
      rcases lt_trichotomy (ω d) (ω b) with hlt | heq | hgt
      · exact Or.inl hlt
      · exact absurd heq hdb
      · rcases lt_trichotomy (ω d) (ω a) with hlt2 | heq2 | hgt2
        · exact absurd ⟨hgt, hlt2⟩ (h312 a b d hab hbd)
        · exact absurd heq2 hda
        · exact Or.inr hgt2
  · intro hlay
    refine ⟨fun i j k hij hjk ⟨hki, hij_v⟩ ↦ ?_, fun i j k hij hjk ⟨hjk_v, hki⟩ ↦ ?_⟩
    · exact not_lt_of_ge ((hlay i k (hij.trans hjk) hki).1 j hij.le hjk.le).2 hij_v
    · rcases (hlay i j hij (hjk_v.trans hki)).2 k hjk with h1 | h2
      · exact not_lt_of_gt h1 hjk_v
      · exact not_lt_of_gt h2 hki

private noncomputable def prependWith {m : ℕ} (v : Fin (m + 2)) (ω : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm (Fin (m + 2)) :=
  Equiv.ofBijective (Fin.cases v (fun i ↦ v.succAbove (ω i)))
    (Finite.injective_iff_bijective.mp fun x y hxy ↦ by
      cases x using Fin.cases with
      | zero => cases y using Fin.cases with
        | zero => rfl
        | succ j => exact absurd hxy (Fin.succAbove_ne v (ω j)).symm
      | succ i => cases y using Fin.cases with
        | zero => exact absurd hxy (Fin.succAbove_ne v (ω i))
        | succ j => exact congrArg Fin.succ (ω.injective (Fin.succAbove_right_inj.mp hxy)))

private theorem prependWith_zero {m : ℕ} (v : Fin (m + 2)) (ω : Equiv.Perm (Fin (m + 1))) :
    prependWith v ω 0 = v := rfl

private theorem prependWith_succ {m : ℕ} (v : Fin (m + 2)) (ω : Equiv.Perm (Fin (m + 1)))
    (i : Fin (m + 1)) : prependWith v ω i.succ = v.succAbove (ω i) := rfl

private theorem prependZero_mem_avoids231And312 {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))}
    (hω : ω ∈ avoids231And312 (m + 1)) :
    prependWith 0 ω ∈ avoids231And312 (m + 2) := by
  rw [mem_avoids231And312, Equiv.Perm.avoidsPattern_perm231_iff,
    Equiv.Perm.avoidsPattern_perm312_iff] at hω ⊢
  have hmono := Fin.strictMono_succAbove (0 : Fin (m + 2))
  refine ⟨fun i j k hij hjk ⟨hki, hij_v⟩ ↦ ?_, fun i j k hij hjk ⟨hjk_v, hki⟩ ↦ ?_⟩
  · cases i using Fin.cases with
    | zero => rw [prependWith_zero] at hki; exact Fin.not_lt_zero _ hki
    | succ i' => cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j' => cases k using Fin.cases with
        | zero => exact absurd (hij.trans hjk) (Fin.not_lt_zero _)
        | succ k' =>
          rw [prependWith_succ, prependWith_succ] at hki hij_v
          exact hω.1 i' j' k' (Fin.succ_lt_succ_iff.mp hij) (Fin.succ_lt_succ_iff.mp hjk)
            ⟨hmono.lt_iff_lt.mp hki, hmono.lt_iff_lt.mp hij_v⟩
  · cases i using Fin.cases with
    | zero => rw [prependWith_zero] at hki; exact Fin.not_lt_zero _ hki
    | succ i' => cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j' => cases k using Fin.cases with
        | zero => exact absurd (hij.trans hjk) (Fin.not_lt_zero _)
        | succ k' =>
          rw [prependWith_succ, prependWith_succ] at hjk_v hki
          exact hω.2 i' j' k' (Fin.succ_lt_succ_iff.mp hij) (Fin.succ_lt_succ_iff.mp hjk)
            ⟨hmono.lt_iff_lt.mp hjk_v, hmono.lt_iff_lt.mp hki⟩

private theorem prependSuccFirst_mem_avoids231And312 {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))}
    (hω : ω ∈ avoids231And312 (m + 1)) :
    prependWith (ω 0).succ ω ∈ avoids231And312 (m + 2) := by
  rw [mem_avoids231And312, Equiv.Perm.avoidsPattern_perm231_iff,
    Equiv.Perm.avoidsPattern_perm312_iff] at hω ⊢
  have hmono := Fin.strictMono_succAbove ((ω 0).succ)
  refine ⟨fun i j k hij hjk ⟨hki, hij_v⟩ ↦ ?_, fun i j k hij hjk ⟨hjk_v, hki⟩ ↦ ?_⟩
  · cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => exact lt_irrefl _ hij
      | succ j' => cases k using Fin.cases with
        | zero => exact lt_irrefl _ (hij.trans hjk)
        | succ k' =>
          rw [prependWith_zero, prependWith_succ] at hki hij_v
          have h0j' : ω 0 < ω j' := by
            by_contra hle; have hle' : ω j' ≤ ω 0 := not_lt.mp hle
            have hlt_cast : (ω 0).succ.succAbove (ω j') ≤ (ω 0).succ := by
              rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hle')]
              exact le_of_lt (Fin.castSucc_lt_succ_iff.mpr hle')
            exact not_lt_of_ge hlt_cast hij_v
          have h0_lt_j' : (0 : Fin (m + 1)) < j' := by
            rcases eq_or_lt_of_le (Fin.zero_le j') with rfl | h
            · exact absurd h0j' (lt_irrefl _)
            · exact h
          have hk'0 : ω k' < ω 0 := by
            by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
            · have hk'0_eq : k' = 0 := ω.injective heq.symm; subst hk'0_eq
              exact Fin.not_lt_zero _ (h0_lt_j'.trans (Fin.succ_lt_succ_iff.mp hjk))
            · have hgt_succ : (ω 0).succ < (ω 0).succ.succAbove (ω k') := by
                rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)]
                exact Fin.succ_lt_succ_iff.mpr hgt
              exact not_lt_of_gt hgt_succ hki
          exact hω.1 0 j' k' h0_lt_j' (Fin.succ_lt_succ_iff.mp hjk) ⟨hk'0, h0j'⟩
    | succ i' => cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j' => cases k using Fin.cases with
        | zero => exact absurd (hij.trans hjk) (Fin.not_lt_zero _)
        | succ k' =>
          rw [prependWith_succ, prependWith_succ] at hki hij_v
          exact hω.1 i' j' k' (Fin.succ_lt_succ_iff.mp hij) (Fin.succ_lt_succ_iff.mp hjk)
            ⟨hmono.lt_iff_lt.mp hki, hmono.lt_iff_lt.mp hij_v⟩
  · cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => exact lt_irrefl _ hij
      | succ j' => cases k using Fin.cases with
        | zero => exact lt_irrefl _ (hij.trans hjk)
        | succ k' =>
          rw [prependWith_succ] at hjk_v hki; rw [prependWith_zero] at hki
          have hk'0 : ω k' < ω 0 := by
            by_contra hle; have hge : ω 0 ≤ ω k' := not_lt.mp hle
            have hne : ω 0 ≠ ω k' := fun h ↦ by
              have hk0 : k' = 0 := ω.injective h.symm; subst hk0
              exact Fin.not_lt_zero _ (Fin.succ_lt_succ_iff.mp hjk)
            have hgt : ω 0 < ω k' := lt_of_le_of_ne hge hne
            have hge_succ : (ω 0).succ < (ω 0).succ.succAbove (ω k') := by
              rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)]
              exact Fin.succ_lt_succ_iff.mpr hgt
            exact not_lt_of_gt hge_succ hki
          have hj'k' : ω j' < ω k' := hmono.lt_iff_lt.mp hjk_v
          have h0_lt_j' : (0 : Fin (m + 1)) < j' := by
            rcases eq_or_lt_of_le (Fin.zero_le j') with rfl | h
            · exact absurd (hj'k'.trans hk'0) (lt_irrefl _)
            · exact h
          exact hω.2 0 j' k' h0_lt_j' (Fin.succ_lt_succ_iff.mp hjk) ⟨hj'k', hk'0⟩
    | succ i' => cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j' => cases k using Fin.cases with
        | zero => exact absurd (hij.trans hjk) (Fin.not_lt_zero _)
        | succ k' =>
          rw [prependWith_succ, prependWith_succ] at hjk_v hki
          exact hω.2 i' j' k' (Fin.succ_lt_succ_iff.mp hij) (Fin.succ_lt_succ_iff.mp hjk)
            ⟨hmono.lt_iff_lt.mp hjk_v, hmono.lt_iff_lt.mp hki⟩

private noncomputable def removeHead {m : ℕ} (p : Fin (m + 1)) (v : Fin (m + 2))
    (σ : Equiv.Perm (Fin (m + 2)))
    (happ : ∀ i : Fin (m + 1), v.succAbove (p.predAbove (σ i.succ)) = σ i.succ) :
    Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (fun i : Fin (m + 1) ↦ p.predAbove (σ i.succ))
    (Finite.injective_iff_bijective.mp fun i j hij ↦ by
      have h1 : v.succAbove (p.predAbove (σ i.succ)) =
          v.succAbove (p.predAbove (σ j.succ)) := congrArg v.succAbove hij
      rw [happ i, happ j] at h1
      exact @Fin.succ_injective (m + 1) i j (σ.injective h1))

private theorem removeHead_apply {m : ℕ} (p : Fin (m + 1)) (v : Fin (m + 2))
    (σ : Equiv.Perm (Fin (m + 2)))
    (happ : ∀ i : Fin (m + 1), v.succAbove (p.predAbove (σ i.succ)) = σ i.succ)
    (i : Fin (m + 1)) : removeHead p v σ happ i = p.predAbove (σ i.succ) := rfl

private theorem removeHead_mem_avoids231And312 {m : ℕ} (p : Fin (m + 1)) (v : Fin (m + 2))
    (σ : Equiv.Perm (Fin (m + 2)))
    (happ : ∀ i : Fin (m + 1), v.succAbove (p.predAbove (σ i.succ)) = σ i.succ)
    (hσ : σ ∈ avoids231And312 (m + 2)) :
    removeHead p v σ happ ∈ avoids231And312 (m + 1) := by
  rw [mem_avoids231And312, Equiv.Perm.avoidsPattern_perm231_iff,
    Equiv.Perm.avoidsPattern_perm312_iff] at hσ ⊢
  have hmono := Fin.strictMono_succAbove v
  refine ⟨fun i j k hij hjk ⟨hki, hij_v⟩ ↦ ?_, fun i j k hij hjk ⟨hjk_v, hki⟩ ↦ ?_⟩
  · have hki' := hmono.lt_iff_lt.mpr hki; have hij' := hmono.lt_iff_lt.mpr hij_v
    simp only [removeHead_apply, happ] at hki' hij'
    exact hσ.1 i.succ j.succ k.succ (Fin.succ_lt_succ_iff.mpr hij)
      (Fin.succ_lt_succ_iff.mpr hjk) ⟨hki', hij'⟩
  · have hjk' := hmono.lt_iff_lt.mpr hjk_v; have hki' := hmono.lt_iff_lt.mpr hki
    simp only [removeHead_apply, happ] at hjk' hki'
    exact hσ.2 i.succ j.succ k.succ (Fin.succ_lt_succ_iff.mpr hij)
      (Fin.succ_lt_succ_iff.mpr hjk) ⟨hjk', hki'⟩

/-- For every $n \ge 1$, $|\mathrm{Av}_n(231, 312)| = 2^{n-1}$. -/
theorem card_avoids231And312 {n : ℕ} (hn : 1 ≤ n) :
    (avoids231And312 n).card = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [Nat.add_comm]
  induction m with
  | zero =>
    have huniv : avoids231And312 1 = Finset.univ := by
      ext ω; simp only [mem_avoids231And312, Finset.mem_univ, iff_true]
      exact ⟨Equiv.Perm.avoidsPattern_of_lt ω (by decide),
        Equiv.Perm.avoidsPattern_of_lt ω (by decide)⟩
    rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  | succ m ih =>
    let emb0 : {ω : Equiv.Perm (Fin (m + 1)) // ω ∈ avoids231And312 (m + 1)} ↪
        {σ : Equiv.Perm (Fin (m + 2)) // σ ∈ avoids231And312 (m + 2)} :=
      ⟨fun x ↦ ⟨prependWith 0 x.1, prependZero_mem_avoids231And312 x.2⟩, fun a b h ↦ by
        apply Subtype.ext; ext i
        have h1 : prependWith 0 a.1 i.succ = prependWith 0 b.1 i.succ :=
          congrFun (congrArg DFunLike.coe (congrArg Subtype.val h)) i.succ
        rw [prependWith_succ, prependWith_succ] at h1
        exact congrArg Fin.val (Fin.succAbove_right_inj.mp h1)⟩
    let emb1 : {ω : Equiv.Perm (Fin (m + 1)) // ω ∈ avoids231And312 (m + 1)} ↪
        {σ : Equiv.Perm (Fin (m + 2)) // σ ∈ avoids231And312 (m + 2)} :=
      ⟨fun x ↦ ⟨prependWith (x.1 0).succ x.1, prependSuccFirst_mem_avoids231And312 x.2⟩,
        fun a b h ↦ by
          apply Subtype.ext
          have ha0b0 : a.1 0 = b.1 0 := Fin.succ_injective _
            (congrFun (congrArg DFunLike.coe (congrArg Subtype.val h)) 0)
          ext i
          have h1 : prependWith (a.1 0).succ a.1 i.succ = prependWith (b.1 0).succ b.1 i.succ :=
            congrFun (congrArg DFunLike.coe (congrArg Subtype.val h)) i.succ
          rw [prependWith_succ, prependWith_succ, ha0b0] at h1
          exact congrArg Fin.val (Fin.succAbove_right_inj.mp h1)⟩
    have huniv : (Finset.univ :
        Finset {σ : Equiv.Perm (Fin (m + 2)) // σ ∈ avoids231And312 (m + 2)}) =
        Finset.univ.map emb0 ∪ Finset.univ.map emb1 := by
      ext ⟨σ, hσ⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
      by_cases h0 : σ 0 = 0
      · left
        have happ : ∀ i : Fin (m + 1),
            (0 : Fin (m + 1)).castSucc.succAbove ((0 : Fin (m + 1)).predAbove (σ i.succ)) =
              σ i.succ := fun i ↦ Fin.succAbove_predAbove (fun h ↦
          Fin.succ_ne_zero i (σ.injective (h.trans h0.symm)))
        let ω := removeHead 0 (0 : Fin (m + 1)).castSucc σ happ
        refine ⟨⟨ω, removeHead_mem_avoids231And312 0 _ σ happ hσ⟩, Subtype.ext ?_⟩
        ext x; cases x using Fin.cases with
        | zero => exact congrArg Fin.val h0.symm
        | succ i => exact congrArg Fin.val (happ i)
      · right
        have hlay := (mem_avoids231And312_iff_isLayered σ).mp hσ
        have h312 := (mem_avoids231And312.mp hσ).2
        rw [Equiv.Perm.avoidsPattern_perm312_iff] at h312
        obtain ⟨u, hu⟩ := Fin.eq_succ_of_ne_zero h0
        have happ : ∀ i : Fin (m + 1),
            u.succ.succAbove (u.predAbove (σ i.succ)) = σ i.succ := fun i ↦
          Fin.succ_succAbove_predAbove (fun h ↦
            Fin.succ_ne_zero i (σ.injective (h.trans hu.symm)))
        let ω := removeHead u u.succ σ happ
        have hω0 : ω 0 = u := by
          have hpre : σ.symm u.castSucc ≠ 0 := fun h ↦ by
            have h0_eq : u.castSucc = σ 0 := (Equiv.symm_apply_eq σ).mp h
            rw [hu] at h0_eq; exact Fin.ne_of_lt u.castSucc_lt_succ h0_eq
          obtain ⟨i₀, hi₀⟩ := Fin.eq_succ_of_ne_zero hpre
          have hσi₀ : σ i₀.succ = u.castSucc := by rw [← hi₀]; exact σ.apply_symm_apply u.castSucc
          have hi₀_zero : i₀ = 0 := by
            by_contra hi₀_ne
            have h0_lt : (0 : Fin (m + 2)) < Fin.succ 0 := Fin.succ_pos 0
            have h1_lt : Fin.succ 0 < i₀.succ :=
              Fin.succ_lt_succ_iff.mpr (Fin.pos_of_ne_zero hi₀_ne)
            have hlt0 : σ i₀.succ < σ 0 := by rw [hσi₀, hu]; exact u.castSucc_lt_succ
            have h1_le : σ (Fin.succ 0) ≤ σ 0 :=
              ((hlay 0 i₀.succ (h0_lt.trans h1_lt) hlt0).1 (Fin.succ 0) h0_lt.le h1_lt.le).2
            have h1_ne0 : σ (Fin.succ 0) ≠ σ 0 := fun h ↦ (Fin.succ_ne_zero 0) (σ.injective h)
            have h1_ne_i₀ : σ (Fin.succ 0) ≠ σ i₀.succ := fun h ↦
              (Ne.symm hi₀_ne) (Fin.succ_injective _ (σ.injective h))
            have h1_lt_i₀ : σ (Fin.succ 0) < σ i₀.succ := by
              rw [hσi₀]; rw [hu] at h1_le h1_ne0
              exact lt_of_le_of_ne (Fin.le_castSucc_iff.mpr (lt_of_le_of_ne h1_le h1_ne0))
                (hσi₀ ▸ h1_ne_i₀)
            exact h312 0 (Fin.succ 0) i₀.succ h0_lt h1_lt ⟨h1_lt_i₀, hlt0⟩
          subst hi₀_zero; rw [removeHead_apply, hσi₀, Fin.predAbove_castSucc_self]
        refine ⟨⟨ω, removeHead_mem_avoids231And312 u u.succ σ happ hσ⟩, Subtype.ext ?_⟩
        ext x; cases x using Fin.cases with
        | zero =>
          change (prependWith (ω 0).succ ω 0).val = (σ 0).val
          rw [prependWith_zero, hω0, hu]
        | succ i =>
          change (prependWith (ω 0).succ ω i.succ).val = (σ i.succ).val
          rw [prependWith_succ, hω0]; exact congrArg Fin.val (happ i)
    have hdisj : Disjoint (Finset.univ.map emb0) (Finset.univ.map emb1) := by
      rw [Finset.disjoint_left]; rintro _ ha hb
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp ha; obtain ⟨b, _, hba⟩ := Finset.mem_map.mp hb
      exact Fin.succ_ne_zero _ (congrFun (congrArg DFunLike.coe (congrArg Subtype.val hba)) 0)
    have hcard_u := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Finset.card_univ, Finset.card_univ, Fintype.card_coe (avoids231And312 (m + 2)),
      Fintype.card_coe (avoids231And312 (m + 1)), ih (by omega), Nat.add_sub_cancel,
      ← two_mul, ← pow_succ'] at hcard_u
    exact hcard_u

/-- Length of the first decreasing layer of `ω : Equiv.Perm (Fin (k + 1))`, defined as the
number of indices `i : Fin (k + 1)` with `ω i ≤ ω 0`. -/
def firstLayerLen {k : ℕ} (ω : Equiv.Perm (Fin (k + 1))) : ℕ :=
  (Finset.univ.filter fun i : Fin (k + 1) ↦ ω i ≤ ω 0).card

/-- Length of the last decreasing layer of `ω : Equiv.Perm (Fin (k + 1))`, defined as the
number of indices `i : Fin (k + 1)` with `ω (Fin.last k) ≤ ω i`. -/
def lastLayerLen {k : ℕ} (ω : Equiv.Perm (Fin (k + 1))) : ℕ :=
  (Finset.univ.filter fun i : Fin (k + 1) ↦ ω (Fin.last k) ≤ ω i).card

theorem firstLayerLen_pos {k : ℕ} (ω : Equiv.Perm (Fin (k + 1))) : 1 ≤ firstLayerLen ω :=
  Finset.card_pos.mpr ⟨0, by simp⟩

theorem firstLayerLen_le {k : ℕ} (ω : Equiv.Perm (Fin (k + 1))) : firstLayerLen ω ≤ k + 1 :=
  (Finset.card_filter_le Finset.univ (fun i : Fin (k + 1) ↦ ω i ≤ ω 0)).trans (by simp)

theorem lastLayerLen_pos {k : ℕ} (ω : Equiv.Perm (Fin (k + 1))) : 1 ≤ lastLayerLen ω :=
  Finset.card_pos.mpr ⟨Fin.last k, by simp⟩

theorem lastLayerLen_le {k : ℕ} (ω : Equiv.Perm (Fin (k + 1))) : lastLayerLen ω ≤ k + 1 :=
  (Finset.card_filter_le Finset.univ (fun i : Fin (k + 1) ↦ ω (Fin.last k) ≤ ω i)).trans (by simp)

/-- Cardinality of the half-open interval `{x : Fin N | a ≤ x.val ∧ x.val < b}` when `b ≤ N`. -/
theorem card_fin_filter_Ico {N a b : ℕ} (hb : b ≤ N) :
    (Finset.univ.filter fun x : Fin N ↦ a ≤ x.val ∧ x.val < b).card = b - a := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  have himg : (Finset.univ.filter fun x : Fin N ↦ a ≤ x.val ∧ x.val < b).image Fin.val =
      Finset.Ico a b := by
    ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico]
    exact ⟨fun ⟨x, hx, hxm⟩ ↦ hxm ▸ hx, fun ⟨h1, h2⟩ ↦ ⟨⟨m, h2.trans_le hb⟩, ⟨h1, h2⟩, rfl⟩⟩
  rw [himg, Nat.card_Ico]

/-- Cardinality of the initial segment `{x : Fin N | x.val < m}` when `m ≤ N`. -/
theorem card_fin_filter_lt {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun x : Fin N ↦ x.val < m).card = m := by
  have h : (Finset.univ.filter fun x : Fin N ↦ x.val < m) =
      Finset.univ.filter fun x : Fin N ↦ 0 ≤ x.val ∧ x.val < m := by
    ext x; simp
  rw [h, card_fin_filter_Ico hm, Nat.sub_zero]

theorem firstLayer_mem_iff {k : ℕ} {ω : Equiv.Perm (Fin (k + 1))}
    (hω : ω ∈ avoids231And312 (k + 1)) (i : Fin (k + 1)) :
    ω i ≤ ω 0 ↔ i.val < firstLayerLen ω := by
  have hlay := (mem_avoids231And312_iff_isLayered ω).mp hω
  set S := Finset.univ.filter fun j : Fin (k + 1) ↦ ω j ≤ ω 0
  have hdown : ∀ a b : Fin (k + 1), a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rcases eq_or_lt_of_le (Fin.zero_le a) with rfl | ha0
    · exact le_rfl
    · exact ((hlay 0 b (ha0.trans_le hab)
        (lt_of_le_of_ne hb fun h ↦ (ha0.trans_le hab).ne' (ω.injective h))).1 a ha0.le hab).2
  have hsub : S ⊆ Finset.univ.filter fun j : Fin (k + 1) ↦ j.val < S.card := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; by_contra hge
    have hc := Finset.card_le_card
      (fun y hy ↦ hdown y x (Finset.mem_Iic.mp hy) hx : Finset.Iic x ⊆ S)
    rw [Fin.card_Iic] at hc; omega
  have hle_k : S.card ≤ k + 1 := firstLayerLen_le ω
  have heq : S = Finset.univ.filter fun j : Fin (k + 1) ↦ j.val < S.card :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_fin_filter_lt (m := S.card) hle_k])
  have hmem : i ∈ S ↔ i ∈ Finset.univ.filter fun j : Fin (k + 1) ↦ j.val < S.card := by rw [← heq]
  simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, firstLayerLen] using hmem

theorem firstLayer_val_lt_iff {k : ℕ} {ω : Equiv.Perm (Fin (k + 1))}
    (hω : ω ∈ avoids231And312 (k + 1)) (i : Fin (k + 1)) :
    (ω i).val < firstLayerLen ω ↔ i.val < firstLayerLen ω := by
  have himg : (Finset.univ.filter fun j : Fin (k + 1) ↦ ω j ≤ ω 0).image ω =
      Finset.Iic (ω 0) := by
    ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Iic]
    exact ⟨fun ⟨j, hj, hjy⟩ ↦ hjy ▸ hj,
      fun hy ↦ ⟨ω.symm y, by simpa using hy, ω.apply_symm_apply y⟩⟩
  have hcard := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ ω.injective, Fin.card_Iic] at hcard
  have hw0 : (ω 0).val + 1 = firstLayerLen ω := hcard.symm
  rw [← firstLayer_mem_iff hω i]
  have hle_iff : ω i ≤ ω 0 ↔ (ω i).val ≤ (ω 0).val := Iff.rfl
  rw [hle_iff]; omega

theorem firstLayer_anti {k : ℕ} {ω : Equiv.Perm (Fin (k + 1))}
    (hω : ω ∈ avoids231And312 (k + 1)) {i j : Fin (k + 1)}
    (hij : i < j) (hj : j.val < firstLayerLen ω) : ω j < ω i := by
  have hlay := (mem_avoids231And312_iff_isLayered ω).mp hω
  have hj0 : (0 : Fin (k + 1)) < j := (Fin.zero_le i).trans_lt hij
  have hj_lt : ω j < ω 0 := lt_of_le_of_ne ((firstLayer_mem_iff hω j).mpr hj) fun h ↦
    hj0.ne' (ω.injective h)
  exact lt_of_le_of_ne ((hlay 0 j hj0 hj_lt).1 i (Fin.zero_le i) hij.le).1 fun h ↦
    hij.ne' (ω.injective h)

theorem lastLayer_mem_iff {k : ℕ} {ω : Equiv.Perm (Fin (k + 1))}
    (hω : ω ∈ avoids231And312 (k + 1)) (i : Fin (k + 1)) :
    ω (Fin.last k) ≤ ω i ↔ k + 1 - lastLayerLen ω ≤ i.val := by
  have hlay := (mem_avoids231And312_iff_isLayered ω).mp hω
  set T := Finset.univ.filter fun j : Fin (k + 1) ↦ ω (Fin.last k) ≤ ω j
  have hup : ∀ a b : Fin (k + 1), a ≤ b → a ∈ T → b ∈ T := by
    intro a b hab ha; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rcases eq_or_lt_of_le (Fin.le_last b) with rfl | hb_last
    · exact le_rfl
    · exact ((hlay a (Fin.last k) (hab.trans_lt hb_last)
        (lt_of_le_of_ne ha fun h ↦ (hab.trans_lt hb_last).ne' (ω.injective h))).1
        b hab (Fin.le_last b)).1
  have hsub : T ⊆ Finset.univ.filter fun j : Fin (k + 1) ↦ k + 1 - T.card ≤ j.val := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; by_contra hlt
    have hc := Finset.card_le_card
      (fun y hy ↦ hup x y (Finset.mem_Ici.mp hy) hx : Finset.Ici x ⊆ T)
    rw [Fin.card_Ici] at hc; omega
  have heq : T = Finset.univ.filter fun j : Fin (k + 1) ↦ k + 1 - T.card ≤ j.val := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    have hle_k : T.card ≤ k + 1 := lastLayerLen_le ω
    have hfilt : (Finset.univ.filter fun j : Fin (k + 1) ↦ k + 1 - T.card ≤ j.val) =
        Finset.univ.filter fun j : Fin (k + 1) ↦ k + 1 - T.card ≤ j.val ∧ j.val < k + 1 := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨h, j.isLt⟩, fun h ↦ h.1⟩
    rw [hfilt, card_fin_filter_Ico le_rfl]; omega
  have hmem : i ∈ T ↔ i ∈ Finset.univ.filter fun j : Fin (k + 1) ↦ k + 1 - T.card ≤ j.val := by
    rw [← heq]
  simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and, lastLayerLen] using hmem

theorem lastLayer_val_ge_iff {k : ℕ} {ω : Equiv.Perm (Fin (k + 1))}
    (hω : ω ∈ avoids231And312 (k + 1)) (i : Fin (k + 1)) :
    k + 1 - lastLayerLen ω ≤ (ω i).val ↔ k + 1 - lastLayerLen ω ≤ i.val := by
  have himg : (Finset.univ.filter fun j : Fin (k + 1) ↦ ω (Fin.last k) ≤ ω j).image ω =
      Finset.Ici (ω (Fin.last k)) := by
    ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ici]
    exact ⟨fun ⟨j, hj, hjy⟩ ↦ hjy ▸ hj,
      fun hy ↦ ⟨ω.symm y, by simpa using hy, ω.apply_symm_apply y⟩⟩
  have hcard := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ ω.injective, Fin.card_Ici] at hcard
  have hwlast : k + 1 - (ω (Fin.last k)).val = lastLayerLen ω := hcard.symm
  have hle_k : lastLayerLen ω ≤ k + 1 := lastLayerLen_le ω
  rw [← lastLayer_mem_iff hω i]
  have hle_iff : ω (Fin.last k) ≤ ω i ↔ (ω (Fin.last k)).val ≤ (ω i).val := Iff.rfl
  rw [hle_iff]; omega

theorem lastLayer_anti {k : ℕ} {ω : Equiv.Perm (Fin (k + 1))}
    (hω : ω ∈ avoids231And312 (k + 1)) {i j : Fin (k + 1)}
    (hij : i < j) (hi : k + 1 - lastLayerLen ω ≤ i.val) : ω j < ω i := by
  have hlay := (mem_avoids231And312_iff_isLayered ω).mp hω
  have hilast : i < Fin.last k := hij.trans_le (Fin.le_last j)
  have hi_gt : ω (Fin.last k) < ω i := lt_of_le_of_ne ((lastLayer_mem_iff hω i).mpr hi) fun h ↦
    hilast.ne' (ω.injective h)
  exact lt_of_le_of_ne ((hlay i (Fin.last k) hilast hi_gt).1 j hij.le (Fin.le_last j)).2 fun h ↦
    hij.ne' (ω.injective h)

end LayeredPermutations

section FinHelpers

theorem strictMono_eq_of_image_eq {k m : ℕ} {e g : Fin k → Fin m}
    (he : StrictMono e) (hg : StrictMono g)
    (himg : Finset.univ.image e = Finset.univ.image g) : e = g := by
  funext u
  obtain ⟨w, _, hgw⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_image_of_mem e (Finset.mem_univ u))
  have hpre_eq : (Finset.univ.filter fun x : Fin k ↦ e x < e u).image e =
      (Finset.univ.filter fun x : Fin k ↦ g x < e u).image g := by
    ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, _, hgz⟩ := Finset.mem_image.mp
        (himg ▸ Finset.mem_image_of_mem e (Finset.mem_univ x))
      exact ⟨z, hgz.symm ▸ hx, hgz⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, _, hex⟩ := Finset.mem_image.mp
        (himg.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ z))
      exact ⟨x, hex.symm ▸ hz, hex⟩
  have hcard := congrArg Finset.card hpre_eq
  rw [Finset.card_image_of_injective _ he.injective,
    Finset.card_image_of_injective _ hg.injective] at hcard
  have hf1 : (Finset.univ.filter fun x : Fin k ↦ e x < e u) =
      Finset.univ.filter fun x : Fin k ↦ x.val < u.val := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, he.lt_iff_lt, Fin.lt_def]
  have hf2 : (Finset.univ.filter fun x : Fin k ↦ g x < e u) =
      Finset.univ.filter fun x : Fin k ↦ x.val < w.val := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hgw, hg.lt_iff_lt,
      Fin.lt_def]
  rw [hf1, hf2, card_fin_filter_lt u.isLt.le, card_fin_filter_lt w.isLt.le] at hcard
  have huw : u = w := Fin.ext hcard; rw [← hgw, huw]

theorem orderEmbOfFin_univ_val {n : ℕ}
    (h : (Finset.univ : Finset (Fin n)).card = n) (u : Fin n) :
    ((Finset.univ : Finset (Fin n)).orderEmbOfFin h u).val = u.val :=
  congrArg Fin.val (congrFun (strictMono_eq_of_image_eq
    ((Finset.univ : Finset (Fin n)).orderEmbOfFin h).strictMono
    (fun _ _ hw ↦ hw : StrictMono (id : Fin n → Fin n))
    ((Finset.image_orderEmbOfFin_univ _ _).trans Finset.image_id.symm)) u)

theorem perm_mem_iff_of_mapsTo {N : ℕ} (σ : Equiv.Perm (Fin N))
    (A B : Finset (Fin N)) (hcard : A.card = B.card)
    (hmap : ∀ x ∈ A, σ x ∈ B) (x : Fin N) : x ∈ A ↔ σ x ∈ B := by
  have himg : A.image σ = B := Finset.eq_of_subset_of_card_le
    (fun y hy ↦ by obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy; exact hmap z hz)
    (by rw [Finset.card_image_of_injective _ σ.injective, hcard])
  rw [← himg]
  exact ⟨fun hx ↦ Finset.mem_image_of_mem σ hx, fun hx ↦ by
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx; rwa [← σ.injective hzx]⟩

end FinHelpers


/-- The stack-sorting preimage $s^{-1}(\mathrm{Av}_n(231, 312))$ of permutations of `Fin n`
whose West stack-sort avoids both `231` and `312`. -/
def stackPreimage231And312 (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun ω ↦ ω.stackSort ∈ avoids231And312 n

@[simp, grind =]
theorem mem_stackPreimage231And312 {n : ℕ} {ω : Equiv.Perm (Fin n)} :
    ω ∈ stackPreimage231And312 n ↔ ω.stackSort ∈ avoids231And312 n := by
  simp [stackPreimage231And312]

section GluingDecomposition

/-- Restricts a permutation `σ : Equiv.Perm (Fin (m + 1))` that fixes `Fin.last m` to a permutation
of `Fin m` on the initial segment `{0, ..., m - 1}`. -/
noncomputable def restrictLast {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (hlast : σ (Fin.last m) = Fin.last m) : Equiv.Perm (Fin m) :=
  let f : Fin m → Fin m := fun i ↦
    ⟨(σ i.castSucc).val, by
      have hne : σ i.castSucc ≠ Fin.last m := fun h ↦
        (Fin.castSucc_ne_last i) (σ.injective (h.trans hlast.symm))
      have hlt := (σ i.castSucc).isLt
      have hne' : (σ i.castSucc).val ≠ m := fun h ↦ hne (Fin.ext h)
      omega⟩
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun i j hij ↦ by
    have hval : (f i).val = (f j).val := congrArg Fin.val hij
    exact Fin.castSucc_injective m (σ.injective (Fin.ext hval)))

theorem avoids231And312_iff_restrictLast {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (hlast : σ (Fin.last m) = Fin.last m) :
    σ ∈ avoids231And312 (m + 1) ↔ restrictLast σ hlast ∈ avoids231And312 m := by
  rw [mem_avoids231And312, Equiv.Perm.avoidsPattern_perm231_iff,
    Equiv.Perm.avoidsPattern_perm312_iff, mem_avoids231And312,
    Equiv.Perm.avoidsPattern_perm231_iff, Equiv.Perm.avoidsPattern_perm312_iff]
  constructor
  · rintro ⟨h231, h312⟩
    refine ⟨fun i j k hij hjk ⟨hki, hij_v⟩ ↦ ?_, fun i j k hij hjk ⟨hjk_v, hki⟩ ↦ ?_⟩
    · exact h231 i.castSucc j.castSucc k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
        (Fin.castSucc_lt_castSucc_iff.mpr hjk) ⟨hki, hij_v⟩
    · exact h312 i.castSucc j.castSucc k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
        (Fin.castSucc_lt_castSucc_iff.mpr hjk) ⟨hjk_v, hki⟩
  · rintro ⟨h231, h312⟩
    refine ⟨fun i j k hij hjk ⟨hki, hij_v⟩ ↦ ?_, fun i j k hij hjk ⟨hjk_v, hki⟩ ↦ ?_⟩
    · rcases eq_or_lt_of_le (Fin.le_last k) with rfl | hk_lt
      · rw [hlast] at hki; exact not_lt_of_ge (Fin.le_last _) hki
      · obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr hk_lt.ne
        obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (hjk.trans hk_lt).ne
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (hij.trans (hjk.trans hk_lt)).ne
        exact h231 i' j' k' (Fin.castSucc_lt_castSucc_iff.mp hij)
          (Fin.castSucc_lt_castSucc_iff.mp hjk) ⟨hki, hij_v⟩
    · rcases eq_or_lt_of_le (Fin.le_last k) with rfl | hk_lt
      · rw [hlast] at hki; exact not_lt_of_ge (Fin.le_last _) hki
      · obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr hk_lt.ne
        obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (hjk.trans hk_lt).ne
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (hij.trans (hjk.trans hk_lt)).ne
        exact h312 i' j' k' (Fin.castSucc_lt_castSucc_iff.mp hij)
          (Fin.castSucc_lt_castSucc_iff.mp hjk) ⟨hjk_v, hki⟩

/-- Joins standardized permutations `α : Equiv.Perm (Fin k)` and `β : Equiv.Perm (Fin r)` into a
permutation of `Fin (k + r)` using `S` as the left value set and `Sᶜ` as the right value set. -/
noncomputable def joinBySubset {k r : ℕ} {S : Finset (Fin (k + r))}
    (hS : S.card = k) (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin r)) :
    Equiv.Perm (Fin (k + r)) :=
  have hSc : Sᶜ.card = r := by
    rw [Finset.card_compl, Fintype.card_fin, hS, Nat.add_sub_cancel_left]
  let eL := S.orderEmbOfFin hS
  let eR := Sᶜ.orderEmbOfFin hSc
  let f : Fin (k + r) → Fin (k + r) := fun x ↦
    if hx : x.val < k then eL (α ⟨x.val, hx⟩) else eR (β ⟨x.val - k, by omega⟩)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun x y hxy ↦ by
    dsimp only [f] at hxy
    by_cases hx : x.val < k <;> by_cases hy : y.val < k
    · rw [dite_eq_left hx, dite_eq_left hy] at hxy
      have ha := α.injective (eL.injective hxy)
      exact Fin.ext (by have := congrArg Fin.val ha; dsimp at this; exact this)
    · rw [dite_eq_left hx, dite_eq_right hy] at hxy
      exact absurd (hxy ▸ Finset.orderEmbOfFin_mem S hS _)
        (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hSc _))
    · rw [dite_eq_right hx, dite_eq_left hy] at hxy
      exact absurd (hxy.symm ▸ Finset.orderEmbOfFin_mem S hS _)
        (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hSc _))
    · rw [dite_eq_right hx, dite_eq_right hy] at hxy
      have hval := congrArg Fin.val (β.injective (eR.injective hxy))
      dsimp only at hval; exact Fin.ext (by omega))

theorem joinBySubset_apply_lt {k r : ℕ} {S : Finset (Fin (k + r))}
    (hS : S.card = k) (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin r))
    {x : Fin (k + r)} (hx : x.val < k) :
    joinBySubset hS α β x = S.orderEmbOfFin hS (α ⟨x.val, hx⟩) := by
  change (if hx' : x.val < k then _ else _) = _; rw [dite_eq_left hx]

theorem joinBySubset_apply_ge {k r : ℕ} {S : Finset (Fin (k + r))}
    (hS : S.card = k) (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin r))
    {x : Fin (k + r)} (hx : k ≤ x.val) :
    joinBySubset hS α β x =
      Sᶜ.orderEmbOfFin
        (by rw [Finset.card_compl, Fintype.card_fin, hS, Nat.add_sub_cancel_left])
        (β ⟨x.val - k, by omega⟩) := by
  change (if hx' : x.val < k then _ else _) = _; rw [dite_eq_right (Nat.not_lt.mpr hx)]

theorem joinBySubset_avoids_left_right {k r : ℕ} {S : Finset (Fin (k + r))}
    (hS : S.card = k) (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin r))
    (hjoin : joinBySubset hS α β ∈ avoids231And312 (k + r)) :
    α ∈ avoids231And312 k ∧ β ∈ avoids231And312 r := by
  rw [mem_avoids231And312, Equiv.Perm.avoidsPattern_perm231_iff,
    Equiv.Perm.avoidsPattern_perm312_iff] at hjoin
  have hSc : Sᶜ.card = r := by
    rw [Finset.card_compl, Fintype.card_fin, hS, Nat.add_sub_cancel_left]
  refine ⟨?_, ?_⟩
  · rw [mem_avoids231And312, Equiv.Perm.avoidsPattern_perm231_iff,
      Equiv.Perm.avoidsPattern_perm312_iff]
    refine ⟨fun i j l hij hjl ⟨hli, hij_v⟩ ↦ ?_, fun i j l hij hjl ⟨hjl_v, hli⟩ ↦ ?_⟩
    · have h1 := hjoin.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨l.val, by omega⟩ hij hjl
      simp only [joinBySubset_apply_lt hS α β (x := ⟨i.val, by omega⟩) i.isLt,
        joinBySubset_apply_lt hS α β (x := ⟨j.val, by omega⟩) j.isLt,
        joinBySubset_apply_lt hS α β (x := ⟨l.val, by omega⟩) l.isLt] at h1
      exact h1 ⟨(S.orderEmbOfFin hS).lt_iff_lt.mpr hli, (S.orderEmbOfFin hS).lt_iff_lt.mpr hij_v⟩
    · have h1 := hjoin.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨l.val, by omega⟩ hij hjl
      simp only [joinBySubset_apply_lt hS α β (x := ⟨i.val, by omega⟩) i.isLt,
        joinBySubset_apply_lt hS α β (x := ⟨j.val, by omega⟩) j.isLt,
        joinBySubset_apply_lt hS α β (x := ⟨l.val, by omega⟩) l.isLt] at h1
      exact h1 ⟨(S.orderEmbOfFin hS).lt_iff_lt.mpr hjl_v, (S.orderEmbOfFin hS).lt_iff_lt.mpr hli⟩
  · rw [mem_avoids231And312, Equiv.Perm.avoidsPattern_perm231_iff,
      Equiv.Perm.avoidsPattern_perm312_iff]
    refine ⟨fun i j l hij hjl ⟨hli, hij_v⟩ ↦ ?_, fun i j l hij hjl ⟨hjl_v, hli⟩ ↦ ?_⟩
    · have h1 := hjoin.1 ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩ ⟨k + l.val, by omega⟩
        (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
      rw [joinBySubset_apply_ge hS _ _ (by dsimp; omega),
        joinBySubset_apply_ge hS _ _ (by dsimp; omega),
        joinBySubset_apply_ge hS _ _ (by dsimp; omega)] at h1
      have hi_eq : (⟨k + i.val - k, by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
      have hj_eq : (⟨k + j.val - k, by omega⟩ : Fin r) = j := Fin.ext (by dsimp; omega)
      have hl_eq : (⟨k + l.val - k, by omega⟩ : Fin r) = l := Fin.ext (by dsimp; omega)
      rw [hi_eq, hj_eq, hl_eq] at h1
      exact h1 ⟨(Sᶜ.orderEmbOfFin hSc).lt_iff_lt.mpr hli,
        (Sᶜ.orderEmbOfFin hSc).lt_iff_lt.mpr hij_v⟩
    · have h1 := hjoin.2 ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩ ⟨k + l.val, by omega⟩
        (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
      rw [joinBySubset_apply_ge hS _ _ (by dsimp; omega),
        joinBySubset_apply_ge hS _ _ (by dsimp; omega),
        joinBySubset_apply_ge hS _ _ (by dsimp; omega)] at h1
      have hi_eq : (⟨k + i.val - k, by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
      have hj_eq : (⟨k + j.val - k, by omega⟩ : Fin r) = j := Fin.ext (by dsimp; omega)
      have hl_eq : (⟨k + l.val - k, by omega⟩ : Fin r) = l := Fin.ext (by dsimp; omega)
      rw [hi_eq, hj_eq, hl_eq] at h1
      exact h1 ⟨(Sᶜ.orderEmbOfFin hSc).lt_iff_lt.mpr hjl_v,
        (Sᶜ.orderEmbOfFin hSc).lt_iff_lt.mpr hli⟩

/-- Glues standardized permutations `ℓ : Equiv.Perm (Fin k)` and `r' : Equiv.Perm (Fin r)` around
the global maximum `Fin.last (k + r)` placed at index `k`, using `S` as the left value set. -/
noncomputable def layeredGluePerm {k r : ℕ} {S : Finset (Fin (k + r))}
    (hS : S.card = k) (ℓ : Equiv.Perm (Fin k)) (r' : Equiv.Perm (Fin r)) :
    Equiv.Perm (Fin (k + r + 1)) :=
  have hSc : Sᶜ.card = r := by
    rw [Finset.card_compl, Fintype.card_fin, hS, Nat.add_sub_cancel_left]
  let eL := S.orderEmbOfFin hS
  let eR := Sᶜ.orderEmbOfFin hSc
  let f : Fin (k + r + 1) → Fin (k + r + 1) := fun x ↦
    if hx : x.val < k then (eL (ℓ ⟨x.val, hx⟩)).castSucc
    else if hxk : x.val = k then Fin.last (k + r)
    else (eR (r' ⟨x.val - (k + 1), by omega⟩)).castSucc
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun x y hxy ↦ by
    dsimp only [f] at hxy
    by_cases hx1 : x.val < k
    · rw [dite_eq_left hx1] at hxy; by_cases hy1 : y.val < k
      · rw [dite_eq_left hy1] at hxy
        have ha := ℓ.injective (eL.injective (Fin.castSucc_injective _ hxy))
        exact Fin.ext (by have := congrArg Fin.val ha; dsimp at this; exact this)
      · rw [dite_eq_right hy1] at hxy; by_cases hy2 : y.val = k
        · rw [dite_eq_left hy2] at hxy; exact absurd hxy (Fin.castSucc_ne_last _)
        · rw [dite_eq_right hy2] at hxy
          exact absurd ((Fin.castSucc_injective _ hxy) ▸ Finset.orderEmbOfFin_mem S hS _)
            (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hSc _))
    · rw [dite_eq_right hx1] at hxy; by_cases hx2 : x.val = k
      · rw [dite_eq_left hx2] at hxy; by_cases hy1 : y.val < k
        · rw [dite_eq_left hy1] at hxy; exact absurd hxy.symm (Fin.castSucc_ne_last _)
        · rw [dite_eq_right hy1] at hxy; by_cases hy2 : y.val = k
          · exact Fin.ext (hx2.trans hy2.symm)
          · rw [dite_eq_right hy2] at hxy; exact absurd hxy.symm (Fin.castSucc_ne_last _)
      · rw [dite_eq_right hx2] at hxy; by_cases hy1 : y.val < k
        · rw [dite_eq_left hy1] at hxy
          exact absurd ((Fin.castSucc_injective _ hxy.symm) ▸ Finset.orderEmbOfFin_mem S hS _)
            (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hSc _))
        · rw [dite_eq_right hy1] at hxy; by_cases hy2 : y.val = k
          · rw [dite_eq_left hy2] at hxy; exact absurd hxy (Fin.castSucc_ne_last _)
          · rw [dite_eq_right hy2] at hxy
            have hval := congrArg Fin.val
              (r'.injective (eR.injective (Fin.castSucc_injective _ hxy)))
            dsimp only at hval; exact Fin.ext (by omega))

theorem layeredGluePerm_eq_of_set_eq {k r : ℕ} {S₁ S₂ : Finset (Fin (k + r))}
    (h1 : S₁.card = k) (h2 : S₂.card = k) (hS : S₁ = S₂)
    (a : Equiv.Perm (Fin k)) (b : Equiv.Perm (Fin r)) :
    layeredGluePerm h1 a b = layeredGluePerm h2 a b := by
  subst hS; rfl

theorem layeredGluePerm_apply_lt {k r : ℕ} {S : Finset (Fin (k + r))}
    (hS : S.card = k) (ℓ : Equiv.Perm (Fin k)) (r' : Equiv.Perm (Fin r))
    {x : Fin (k + r + 1)} (hx : x.val < k) :
    layeredGluePerm hS ℓ r' x = (S.orderEmbOfFin hS (ℓ ⟨x.val, hx⟩)).castSucc := by
  change (if hx' : x.val < k then _ else if _ : x.val = k then _ else _) = _; rw [dite_eq_left hx]

theorem layeredGluePerm_apply_mid {k r : ℕ} {S : Finset (Fin (k + r))}
    (hS : S.card = k) (ℓ : Equiv.Perm (Fin k)) (r' : Equiv.Perm (Fin r)) :
    layeredGluePerm hS ℓ r' ⟨k, by omega⟩ = Fin.last (k + r) := by
  change (if hx' : k < k then _ else if hxk : k = k then _ else _) = _
  rw [dite_eq_right (lt_irrefl _), dite_eq_left rfl]

theorem layeredGluePerm_apply_gt {k r : ℕ} {S : Finset (Fin (k + r))}
    (hS : S.card = k) (ℓ : Equiv.Perm (Fin k)) (r' : Equiv.Perm (Fin r))
    {x : Fin (k + r + 1)} (hx : k < x.val) :
    layeredGluePerm hS ℓ r' x =
      (Sᶜ.orderEmbOfFin
        (by rw [Finset.card_compl, Fintype.card_fin, hS, Nat.add_sub_cancel_left])
        (r' ⟨x.val - (k + 1), by omega⟩)).castSucc := by
  change (if hx' : x.val < k then _ else if hxk : x.val = k then _ else _) = _
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

theorem ofFn_layeredGluePerm_eq_append {k r : ℕ} {S : Finset (Fin (k + r))}
    (hS : S.card = k) (ℓ : Equiv.Perm (Fin k)) (r' : Equiv.Perm (Fin r)) :
    let hSc : Sᶜ.card = r := by
      rw [Finset.card_compl, Fintype.card_fin, hS, Nat.add_sub_cancel_left]
    List.ofFn (layeredGluePerm hS ℓ r') =
      (List.ofFn ℓ).map (fun u ↦ (S.orderEmbOfFin hS u).castSucc) ++
        Fin.last (k + r) :: (List.ofFn r').map (fun v ↦ (Sᶜ.orderEmbOfFin hSc v).castSucc) := by
  intro hSc; apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_map, List.length_cons]; omega
  · intro i hi1 hi2; simp only [List.length_ofFn] at hi1; simp only [List.getElem_ofFn]
    by_cases hlt : i < k
    · rw [List.getElem_append_left (by simp only [List.length_map, List.length_ofFn]; exact hlt)]
      simp only [List.getElem_map, List.getElem_ofFn]; exact layeredGluePerm_apply_lt hS ℓ r' hlt
    · rw [List.getElem_append_right (by simp only [List.length_map, List.length_ofFn]; omega)]
      simp only [List.length_map, List.length_ofFn]
      rcases eq_or_lt_of_le (Nat.not_lt.mp hlt) with heq | hgt
      · have hsub : i - k = 0 := by omega
        simp only [hsub, List.getElem_cons_zero]
        have hp_eq : (⟨i, hi1⟩ : Fin (k + r + 1)) = ⟨k, by omega⟩ := Fin.ext heq.symm
        rw [hp_eq]; exact layeredGluePerm_apply_mid hS ℓ r'
      · have hsub : i - k = (i - (k + 1)) + 1 := by omega
        simp only [hsub, List.getElem_cons_succ, List.getElem_map, List.getElem_ofFn]
        exact layeredGluePerm_apply_gt hS ℓ r' hgt

private lemma ofFn_stackSort {n : ℕ} (p : Equiv.Perm (Fin n)) :
    List.ofFn p.stackSort = (List.ofFn p).stackSort := by
  simp only [List.ofFn_eq_map, Equiv.Perm.map_finRange_stackSort]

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

theorem layeredGluePerm_stackSort_apply_last {k r : ℕ} {S : Finset (Fin (k + r))}
    (hS : S.card = k) (ℓ : Equiv.Perm (Fin k)) (r' : Equiv.Perm (Fin r)) :
    (layeredGluePerm hS ℓ r').stackSort (Fin.last (k + r)) = Fin.last (k + r) := by
  have hSc : Sᶜ.card = r := by
    rw [Finset.card_compl, Fintype.card_fin, hS, Nat.add_sub_cancel_left]
  have hL_lt : ∀ x ∈ (List.ofFn ℓ).map (fun u ↦ (S.orderEmbOfFin hS u).castSucc),
      x < Fin.last (k + r) := fun x hx ↦ by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; exact Fin.castSucc_lt_last _
  have hR_lt : ∀ x ∈ (List.ofFn r').map (fun v ↦ (Sᶜ.orderEmbOfFin hSc v).castSucc),
      x < Fin.last (k + r) := fun x hx ↦ by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx; exact Fin.castSucc_lt_last _
  have hss : List.ofFn (layeredGluePerm hS ℓ r').stackSort =
      ((List.ofFn ℓ).map (fun u ↦ (S.orderEmbOfFin hS u).castSucc)).stackSort ++
        ((List.ofFn r').map (fun v ↦ (Sᶜ.orderEmbOfFin hSc v).castSucc)).stackSort ++
        [Fin.last (k + r)] := by
    rw [ofFn_stackSort, ofFn_layeredGluePerm_eq_append hS ℓ r']
    exact stackSort_append_strictMax_append _ _ _ hL_lt hR_lt
  have hget := congrArg (fun l : List (Fin (k + r + 1)) ↦ l[k + r]?) hss
  rw [List.getElem?_ofFn] at hget
  simp only [lt_add_iff_pos_right, zero_lt_one, ↓reduceDIte] at hget
  rw [List.getElem?_append_right (by simp)] at hget
  have hidx : k + r - (((List.ofFn ℓ).map (fun u ↦ (S.orderEmbOfFin hS u).castSucc)).stackSort ++
      ((List.ofFn r').map (fun v ↦ (Sᶜ.orderEmbOfFin hSc v).castSucc)).stackSort).length = 0 := by
    simp
  rw [hidx] at hget
  simp only [List.getElem?_singleton, ↓reduceIte, Option.some.injEq] at hget; exact hget

theorem restrictLast_layeredGluePerm_stackSort {k r : ℕ} {S : Finset (Fin (k + r))}
    (hS : S.card = k) (ℓ : Equiv.Perm (Fin k)) (r' : Equiv.Perm (Fin r)) :
    restrictLast (layeredGluePerm hS ℓ r').stackSort
      (layeredGluePerm_stackSort_apply_last hS ℓ r') =
      joinBySubset hS ℓ.stackSort r'.stackSort := by
  have hSc : Sᶜ.card = r := by
    rw [Finset.card_compl, Fintype.card_fin, hS, Nat.add_sub_cancel_left]
  have hfL : StrictMono (fun u : Fin k ↦ (S.orderEmbOfFin hS u).castSucc) :=
    fun _ _ hu ↦ Fin.castSucc_lt_castSucc_iff.mpr ((S.orderEmbOfFin hS).strictMono hu)
  have hfR : StrictMono (fun v : Fin r ↦ (Sᶜ.orderEmbOfFin hSc v).castSucc) :=
    fun _ _ hv ↦ Fin.castSucc_lt_castSucc_iff.mpr ((Sᶜ.orderEmbOfFin hSc).strictMono hv)
  have hL_lt : ∀ x ∈ (List.ofFn ℓ).map (fun u ↦ (S.orderEmbOfFin hS u).castSucc),
      x < Fin.last (k + r) := fun x hx ↦ by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; exact Fin.castSucc_lt_last _
  have hR_lt : ∀ x ∈ (List.ofFn r').map (fun v ↦ (Sᶜ.orderEmbOfFin hSc v).castSucc),
      x < Fin.last (k + r) := fun x hx ↦ by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx; exact Fin.castSucc_lt_last _
  have hss : List.ofFn (layeredGluePerm hS ℓ r').stackSort =
      (List.ofFn ℓ.stackSort).map (fun u ↦ (S.orderEmbOfFin hS u).castSucc) ++
        (List.ofFn r'.stackSort).map (fun v ↦ (Sᶜ.orderEmbOfFin hSc v).castSucc) ++
        [Fin.last (k + r)] := by
    rw [ofFn_stackSort, ofFn_layeredGluePerm_eq_append hS ℓ r',
      stackSort_append_strictMax_append _ _ _ hL_lt hR_lt,
      stackSort_map_strictMono _ hfL, stackSort_map_strictMono _ hfR,
      ofFn_stackSort, ofFn_stackSort]
  ext i
  have hget := congrArg (fun l : List (Fin (k + r + 1)) ↦ l[i.val]?) hss
  rw [List.getElem?_ofFn, dite_eq_left (Nat.lt_succ_of_lt i.isLt)] at hget
  have hrl : ((restrictLast (layeredGluePerm hS ℓ r').stackSort
      (layeredGluePerm_stackSort_apply_last hS ℓ r')) i).castSucc =
      (layeredGluePerm hS ℓ r').stackSort i.castSucc := rfl
  by_cases hik : i.val < k
  · simp only [List.getElem?_append, List.length_append, List.length_map, List.length_ofFn,
      show i.val < k + r from i.isLt, hik, ↓reduceDIte, ↓reduceIte, List.getElem?_map,
      List.getElem?_ofFn, Option.map_some] at hget
    have hget' : ((S.orderEmbOfFin hS) (ℓ.stackSort ⟨i.val, hik⟩)).castSucc =
        ((restrictLast (layeredGluePerm hS ℓ r').stackSort
          (layeredGluePerm_stackSort_apply_last hS ℓ r')) i).castSucc := by
      rw [hrl]; exact Option.some.inj hget.symm
    rw [joinBySubset_apply_lt hS _ _ hik]
    exact congrArg Fin.val (Fin.castSucc_injective (k + r) hget').symm
  · have hik_ge : k ≤ i.val := Nat.not_lt.mp hik
    simp only [List.getElem?_append, List.length_append, List.length_map, List.length_ofFn,
      show i.val < k + r from i.isLt, hik, ↓reduceDIte, ↓reduceIte, List.getElem?_map,
      List.getElem?_ofFn, show i.val - k < r by omega, Option.map_some] at hget
    have hget' : ((Sᶜ.orderEmbOfFin hSc) (r'.stackSort ⟨i.val - k, by omega⟩)).castSucc =
        ((restrictLast (layeredGluePerm hS ℓ r').stackSort
          (layeredGluePerm_stackSort_apply_last hS ℓ r')) i).castSucc := by
      rw [hrl]; exact Option.some.inj hget.symm
    rw [joinBySubset_apply_ge hS _ _ hik_ge]
    exact congrArg Fin.val (Fin.castSucc_injective (k + r) hget').symm

theorem layeredGluePerm_mem_stackPreimage_iff {k r : ℕ} {S : Finset (Fin (k + r))}
    (hS : S.card = k) (ℓ : Equiv.Perm (Fin k)) (r' : Equiv.Perm (Fin r)) :
    layeredGluePerm hS ℓ r' ∈ stackPreimage231And312 (k + r + 1) ↔
      joinBySubset hS ℓ.stackSort r'.stackSort ∈ avoids231And312 (k + r) := by
  rw [mem_stackPreimage231And312,
    avoids231And312_iff_restrictLast _ (layeredGluePerm_stackSort_apply_last hS ℓ r'),
    restrictLast_layeredGluePerm_stackSort]

theorem layeredGluePerm_congr_set {k r : ℕ} {S₁ S₂ : Finset (Fin (k + r))}
    (h1 : S₁.card = k) (h2 : S₂.card = k) (hS : S₁ = S₂)
    {a₁ a₂ : Equiv.Perm (Fin k)} (ha : a₁ = a₂)
    {b₁ b₂ : Equiv.Perm (Fin r)} (hb : b₁ = b₂) :
    layeredGluePerm h1 a₁ b₁ = layeredGluePerm h2 a₂ b₂ := by
  subst hS ha hb; rfl

end GluingDecomposition

end Papers.arxiv_2505_18295
