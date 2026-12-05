module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.SavagePartition

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turán's Planar Separator Theorem

This module proves Turán's `k`-occurrence planar separator theorem (`Theorem partitionthm2`,
`prelims.tex:160-168`), giving `|Z₀| = |Z'₀| ≥ s / 9^k` and `|V*| ≤ 450 k √n`, by running the
Babai–Pudlák–Rödl–Szemerédi tree-pruning induction on an `n`-leaf planar partition tree.

## Main results

* `turan_separator`: Turán's `k`-occurrence planar separator theorem (`Theorem partitionthm2`).
-/

public section

namespace Papers.arxiv_2509_11322

open Finset

/-! ### 3. Turán's `k`-Occurrence Planar Separator Theorem (`Theorem partitionthm2`) -/

/-- Exact BPRS denominator sequence: `D(m) = 4 · 3^(m - 2) - 1` for `m ≥ 2`, satisfying
`D(2) = 3`, `D(m) = 3 D(m - 1) + 2` for `m ≥ 3`, and `D(2 k) ≤ 9^k` for `k ≥ 1`. -/
private noncomputable def bprsDenom (m : ℕ) : ℝ :=
  if m ≤ 1 then 1 else 4 * (3 : ℝ) ^ (m - 2) - 1

private lemma bprsDenom_pos (m : ℕ) : 0 < bprsDenom m := by
  unfold bprsDenom
  split_ifs with h
  · norm_num
  · have : (1 : ℝ) ≤ (3 : ℝ) ^ (m - 2) := one_le_pow₀ (by norm_num)
    linarith

private lemma bprsDenom_two : bprsDenom 2 = 3 := by
  simp [bprsDenom]; norm_num

private lemma bprsDenom_rec {m : ℕ} (hm : 3 ≤ m) :
    bprsDenom m = 3 * bprsDenom (m - 1) + 2 := by
  have h1 : ¬ m ≤ 1 := by omega
  have h2 : ¬ m - 1 ≤ 1 := by omega
  simp only [bprsDenom, h1, h2, ↓reduceIte]
  have heq : m - 2 = (m - 1 - 2) + 1 := by omega
  rw [heq, pow_succ]
  ring

private lemma bprsDenom_le_nine_pow {k : ℕ} (hk : 1 ≤ k) :
    bprsDenom (2 * k) ≤ (9 : ℝ) ^ k := by
  have h1 : ¬ 2 * k ≤ 1 := by omega
  simp only [bprsDenom, h1, ↓reduceIte]
  have hexp : (3 : ℝ) ^ (2 * k - 2) = (9 : ℝ) ^ (k - 1) := by
    have h2 : 2 * k - 2 = 2 * (k - 1) := by omega
    rw [h2, pow_mul]; norm_num
  have h9 : (9 : ℝ) ^ k = 9 * (9 : ℝ) ^ (k - 1) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, pow_succ]
    ring
  have hpos : (0 : ℝ) ≤ (9 : ℝ) ^ (k - 1) := by positivity
  rw [hexp, h9]
  linarith

/-- Finding a deepest node in a valid partition tree `T` satisfying a predicate `P` that holds
at the root. -/
private lemma partitionTree_exists_deepest {V : Type*} [Fintype V] [DecidableEq V]
    (T : PartitionTree V) (hV : T.IsValid)
    (P : Finset V → Prop) (hroot : P T.rootVerts) :
    (∃ vs ∈ T.leaves, vs ∈ T.allNodes ∧ P vs) ∨
    (∃ vs vsL vsR : Finset V, vs ∈ T.allNodes ∧ vsL ∈ T.allNodes ∧ vsR ∈ T.allNodes ∧
      vsL ∪ vsR = vs ∧ P vs ∧ ¬ P vsL ∧ ¬ P vsR) := by
  have hroot_mem : ∀ U : PartitionTree V, U.rootVerts ∈ U.allNodes := fun U => by
    cases U <;> simp
  induction T with
  | leaf vs =>
    exact Or.inl ⟨vs, List.mem_singleton_self _, List.mem_singleton_self _, hroot⟩
  | node vs l r ihl ihr =>
    obtain ⟨_, hu, hvl, hvr⟩ := hV
    by_cases hl : P l.rootVerts
    · rcases ihl hvl hl with ⟨u, huL, huN, hPu⟩ |
          ⟨u, uL, uR, huN, hlN, hrN, hun, hPu, hnl, hnr⟩
      · exact Or.inl ⟨u, List.mem_append_left _ huL,
          List.mem_cons_of_mem _ (List.mem_append_left _ huN), hPu⟩
      · exact Or.inr ⟨u, uL, uR,
          List.mem_cons_of_mem _ (List.mem_append_left _ huN),
          List.mem_cons_of_mem _ (List.mem_append_left _ hlN),
          List.mem_cons_of_mem _ (List.mem_append_left _ hrN),
          hun, hPu, hnl, hnr⟩
    · by_cases hr : P r.rootVerts
      · rcases ihr hvr hr with ⟨u, huL, huN, hPu⟩ |
            ⟨u, uL, uR, huN, hlN, hrN, hun, hPu, hnl, hnr⟩
        · exact Or.inl ⟨u, List.mem_append_right _ huL,
            List.mem_cons_of_mem _ (List.mem_append_right _ huN), hPu⟩
        · exact Or.inr ⟨u, uL, uR,
            List.mem_cons_of_mem _ (List.mem_append_right _ huN),
            List.mem_cons_of_mem _ (List.mem_append_right _ hlN),
            List.mem_cons_of_mem _ (List.mem_append_right _ hrN),
            hun, hPu, hnl, hnr⟩
      · exact Or.inr ⟨vs, l.rootVerts, r.rootVerts, List.mem_cons_self,
          List.mem_cons_of_mem _ (List.mem_append_left _ (hroot_mem l)),
          List.mem_cons_of_mem _ (List.mem_append_right _ (hroot_mem r)),
          hu, hroot, hl, hr⟩

/-- BPRS tree-pruning lemma on any valid `PartitionTree` whose leaves are singletons: separates
`Z₁` and `Z₂` (with max multiplicities `a, b` in `U`, `a + b = m`) using at most `m` tree nodes
while retaining at least `|Z₁| / bprsDenom m` labels from each side. -/
private lemma bprs_tree_separator {n : ℕ} {α : Type*} [DecidableEq α]
    (T : PartitionTree (Fin n)) (hTroot : T.rootVerts = Finset.univ) (hTvalid : T.IsValid)
    (hTleaf1 : ∀ vs ∈ T.leaves, vs.card = 1) (label : Fin n → Option α) :
    ∀ (m a b : ℕ), a + b = m →
    ∀ (Z₁ Z₂ : Finset α), Disjoint Z₁ Z₂ → Z₁.card = Z₂.card →
    ∀ (U : Finset (Fin n)),
      (∀ z ∈ Z₁, (U.filter fun v => label v = some z).card ≤ a) →
      (∀ z' ∈ Z₂, (U.filter fun v => label v = some z').card ≤ b) →
      ∃ (A₁ B₁ : Finset α) (Q : List (Finset (Fin n))) (UA UB : Finset (Fin n)),
        A₁ ⊆ Z₁ ∧ B₁ ⊆ Z₂ ∧ A₁.card = B₁.card ∧
        (Z₁.card : ℝ) / bprsDenom m ≤ (A₁.card : ℝ) ∧
        Q.length ≤ m ∧ (∀ vs ∈ Q, vs ∈ T.allNodes) ∧
        Disjoint UA UB ∧ UA ∪ UB = U ∧
        (∀ z ∈ A₁, ∀ v ∈ UB, label v ≠ some z) ∧
        (∀ z' ∈ B₁, ∀ v ∈ UA, label v ≠ some z') ∧
        (∀ u ∈ UA, ∀ v ∈ UB, ∃ vs ∈ Q, (u ∈ vs ∧ v ∉ vs) ∨ (v ∈ vs ∧ u ∉ vs)) := by
  classical
  intro m
  induction m with
  | zero =>
    intro a b hab Z₁ Z₂ _ hs U hocc1 _
    have ha0 : a = 0 := by omega
    refine ⟨Z₁, Z₂, [], ∅, U, Finset.Subset.refl _, Finset.Subset.refl _, hs,
      by simp [bprsDenom], le_rfl, (fun _ h => by cases h),
      Finset.disjoint_empty_left _, Finset.empty_union _, ?_,
      fun _ _ _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _)⟩
    intro z hz v hv hlv
    have hcard : 1 ≤ (U.filter fun x => label x = some z).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hlv⟩⟩
    have := hocc1 z hz; omega
  | succ m ih =>
    intro a b hab Z₁ Z₂ hdisj hs U hocc1 hocc2
    -- Edge cases: `Z₁ = ∅`, `a = 0`, or `b = 0`.
    by_cases hs0 : Z₁.card = 0
    · refine ⟨∅, ∅, [], U, ∅, Finset.empty_subset _, Finset.empty_subset _, rfl,
        by simp [hs0], Nat.zero_le _, (fun _ h => by cases h),
        Finset.disjoint_empty_right _, Finset.union_empty _,
        fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _),
        fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
    by_cases ha0 : a = 0
    · refine ⟨Z₁, Z₂, [], ∅, U, Finset.Subset.refl _, Finset.Subset.refl _, hs, ?_,
        Nat.zero_le _, (fun _ h => by cases h),
        Finset.disjoint_empty_left _, Finset.empty_union _, ?_,
        fun _ _ _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _)⟩
      · have hge1 : 1 ≤ bprsDenom (m + 1) := by
          unfold bprsDenom
          split_ifs
          · norm_num
          · have : (1 : ℝ) ≤ (3 : ℝ) ^ (m + 1 - 2) := one_le_pow₀ (by norm_num)
            linarith
        exact div_le_self (by positivity) hge1
      · intro z hz v hv hlv
        have hcard : 1 ≤ (U.filter fun x => label x = some z).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hlv⟩⟩
        have := hocc1 z hz; omega
    by_cases hb0 : b = 0
    · refine ⟨Z₁, Z₂, [], U, ∅, Finset.Subset.refl _, Finset.Subset.refl _, hs, ?_,
        Nat.zero_le _, (fun _ h => by cases h),
        Finset.disjoint_empty_right _, Finset.union_empty _,
        fun _ _ _ h => absurd h (Finset.notMem_empty _), ?_,
        fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
      · have hge1 : 1 ≤ bprsDenom (m + 1) := by
          unfold bprsDenom
          split_ifs
          · norm_num
          · have : (1 : ℝ) ≤ (3 : ℝ) ^ (m + 1 - 2) := one_le_pow₀ (by norm_num)
            linarith
        exact div_le_self (by positivity) hge1
      · intro z' hz' v hv hlv
        have hcard : 1 ≤ (U.filter fun x => label x = some z').card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hlv⟩⟩
        have := hocc2 z' hz'; omega
    -- Now `a ≥ 1`, `b ≥ 1`, so `m + 1 ≥ 2`.
    have hm1_ge2 : 2 ≤ m + 1 := by omega
    let s : ℝ := (Z₁.card : ℝ)
    have hs_pos : 0 < s := Nat.cast_pos.mpr (by omega)
    let f : ℝ := 1 / bprsDenom (m + 1)
    have hf_pos : 0 < f := one_div_pos.mpr (bprsDenom_pos _)
    let c : ℝ := if m + 1 = 2 then 2 / 3 else (2 / 3) * (1 + f)
    have hc_bounds : 2 / 3 ≤ c ∧ c ≤ 8 / 9 ∧ f ≤ 1 - c ∧
        (3 ≤ m + 1 → (1 - c) = c / 2 - f ∧ (1 - c) / bprsDenom m = f) := by
      by_cases hm2 : m + 1 = 2
      · have hf2 : f = 1 / 3 := by simp [f, hm2, bprsDenom_two]
        have hc2 : c = 2 / 3 := by simp [c, hm2]
        refine ⟨by linarith, by linarith, by linarith, fun h => by omega⟩
      · have hm3 : 3 ≤ m + 1 := by omega
        have hrec : bprsDenom (m + 1) = 3 * bprsDenom m + 2 := by
          simpa using bprsDenom_rec hm3
        have hDm_ge3 : 3 ≤ bprsDenom m := by
          have hm2' : 2 ≤ m := by omega
          have h1 : ¬ m ≤ 1 := by omega
          simp only [bprsDenom, h1, ↓reduceIte]
          have : (1 : ℝ) ≤ (3 : ℝ) ^ (m - 2) := one_le_pow₀ (by norm_num)
          linarith
        have hD_pos : 0 < bprsDenom (m + 1) := bprsDenom_pos _
        have hDm_pos : 0 < bprsDenom m := bprsDenom_pos _
        have hc_eq : c = (2 / 3) * (1 + f) := by simp [c, hm2]
        have h1mc : 1 - c = bprsDenom m / bprsDenom (m + 1) := by
          rw [hc_eq]
          dsimp [f]
          field_simp
          linarith
        have hcmf : c / 2 - f = bprsDenom m / bprsDenom (m + 1) := by
          rw [hc_eq]
          dsimp [f]
          field_simp
          linarith
        have hfle : f ≤ 1 - c := by
          rw [h1mc]; dsimp [f]
          exact div_le_div_of_nonneg_right (by linarith) hD_pos.le
        have hcle : c ≤ 8 / 9 := by
          rw [hc_eq]; dsimp [f]
          have : 1 / bprsDenom (m + 1) ≤ 1 / 3 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        refine ⟨by rw [hc_eq]; linarith, hcle, hfle, fun _ => ⟨by linarith, ?_⟩⟩
        rw [h1mc, div_div, mul_comm (bprsDenom (m + 1)), ← div_div,
          div_self (ne_of_gt hDm_pos)]
    -- Helper: from two subsets `X₁ ⊆ Z₁`, `X₂ ⊆ Z₂` both of size `≥ t`, shrink both to `min`.
    have hshrink : ∀ (X₁ X₂ : Finset α) (bound : ℝ),
        bound ≤ (X₁.card : ℝ) → bound ≤ (X₂.card : ℝ) →
        ∃ Y₁ Y₂ : Finset α, Y₁ ⊆ X₁ ∧ Y₂ ⊆ X₂ ∧ Y₁.card = Y₂.card ∧ bound ≤ (Y₁.card : ℝ) := by
      intro X₁ X₂ bound h1 h2
      let t := min X₁.card X₂.card
      obtain ⟨Y₁, hY₁_sub, hY₁_card⟩ :=
        Finset.exists_subset_card_eq (Nat.min_le_left X₁.card X₂.card)
      obtain ⟨Y₂, hY₂_sub, hY₂_card⟩ :=
        Finset.exists_subset_card_eq (Nat.min_le_right X₁.card X₂.card)
      refine ⟨Y₁, Y₂, hY₁_sub, hY₂_sub, hY₁_card.trans hY₂_card.symm, ?_⟩
      rw [hY₁_card]
      by_cases hle : X₁.card ≤ X₂.card
      · simpa [t, Nat.min_eq_left hle] using h1
      · simpa [t, Nat.min_eq_right (le_of_not_ge hle)] using h2
    -- Helper: given a node `vs ∈ T.allNodes` with `(hit_side vs).card ≥ (c/2) * s` and
    -- `(hit_other vs).card < c * s`, perform the one-side BPRS step (either immediate win or IH)!
    have hstep_side : ∀ (X₁ X₂ : Finset α) (a' b' : ℕ), a' + b' = m + 1 → 1 ≤ a' → 1 ≤ b' →
        Disjoint X₁ X₂ → X₁.card = X₂.card → X₁.card = Z₁.card →
        (∀ z ∈ X₁, (U.filter fun v => label v = some z).card ≤ a') →
        (∀ z' ∈ X₂, (U.filter fun v => label v = some z').card ≤ b') →
        ∀ vs : Finset (Fin n), vs ∈ T.allNodes →
          (c / 2) * s ≤ ((X₁.filter fun z => ∃ v ∈ U ∩ vs, label v = some z).card : ℝ) →
          ((X₂.filter fun z' => ∃ v ∈ U ∩ vs, label v = some z').card : ℝ) < c * s →
          ∃ (A₁ B₁ : Finset α) (Q : List (Finset (Fin n))) (UA UB : Finset (Fin n)),
            A₁ ⊆ X₁ ∧ B₁ ⊆ X₂ ∧ A₁.card = B₁.card ∧
            (X₁.card : ℝ) / bprsDenom (m + 1) ≤ (A₁.card : ℝ) ∧
            Q.length ≤ m + 1 ∧ (∀ u ∈ Q, u ∈ T.allNodes) ∧
            Disjoint UA UB ∧ UA ∪ UB = U ∧
            (∀ z ∈ A₁, ∀ v ∈ UB, label v ≠ some z) ∧
            (∀ z' ∈ B₁, ∀ v ∈ UA, label v ≠ some z') ∧
            (∀ u ∈ UA, ∀ v ∈ UB, ∃ w ∈ Q, (u ∈ w ∧ v ∉ w) ∨ (v ∈ w ∧ u ∉ w)) := by
      intro X₁ X₂ a' b' hab' ha' hb' hdisjX hsX hXcard hoccX1 hoccX2 vs hvs hhit1 hhit2
      let hit1 := X₁.filter fun z => ∃ v ∈ U ∩ vs, label v = some z
      let hit2 := X₂.filter fun z' => ∃ v ∈ U ∩ vs, label v = some z'
      let X₂_out := X₂ \ hit2
      have hX₂_out_card : (1 - c) * s ≤ (X₂_out.card : ℝ) := by
        have hsub : hit2 ⊆ X₂ := Finset.filter_subset _ _
        have hnat : X₂_out.card + hit2.card = X₂.card := by
          rw [Finset.card_sdiff_of_subset hsub, Nat.sub_add_cancel (Finset.card_le_card hsub)]
        have hreal : (X₂_out.card : ℝ) + (hit2.card : ℝ) = s := by
          have : X₂.card = Z₁.card := hsX.symm.trans hXcard
          dsimp [s]
          exact_mod_cast hnat.trans this
        linarith
      let X_pure := hit1.filter fun z => ∀ v ∈ U \ vs, label v ≠ some z
      let X_split := hit1.filter fun z => ∃ v ∈ U \ vs, label v = some z
      have hps_card : X_pure.card + X_split.card = hit1.card := by
        have hd : Disjoint X_pure X_split :=
          Finset.disjoint_filter.mpr fun z _ h1 ⟨v, hv, hlv⟩ => h1 v hv hlv
        have hu : X_pure ∪ X_split = hit1 := by
          ext z
          simp only [X_pure, X_split, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h
            by_cases hex : ∃ v ∈ U \ vs, label v = some z
            · exact Or.inr ⟨h, hex⟩
            · push Not at hex; exact Or.inl ⟨h, hex⟩
        rw [← Finset.card_union_of_disjoint hd, hu]
      by_cases hpure : f * s ≤ (X_pure.card : ℝ)
      · -- Immediate win with `Q = [vs]`, `UA = U ∩ vs`, `UB = U \ vs`!
        obtain ⟨A₁, B₁, hA₁_sub, hB₁_sub, hAB_card, hA₁_lb⟩ :=
          hshrink X_pure X₂_out (f * s) hpure
            (le_trans (mul_le_mul_of_nonneg_right hc_bounds.2.2.1 hs_pos.le) hX₂_out_card)
        refine ⟨A₁, B₁, [vs], U ∩ vs, U \ vs,
          hA₁_sub.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)),
          hB₁_sub.trans Finset.sdiff_subset, hAB_card, ?_, by simp,
          fun u hu => (List.mem_singleton.mp hu) ▸ hvs,
          Finset.disjoint_left.mpr fun v h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2,
          by ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto,
          ?_, ?_, ?_⟩
        · have : (X₁.card : ℝ) / bprsDenom (m + 1) = f * s := by
            rw [hXcard]; dsimp [f, s]; ring
          linarith
        · intro z hz v hv
          exact (Finset.mem_filter.mp (hA₁_sub hz)).2 v hv
        · intro z' hz' v hv hlv
          have hmem := Finset.mem_sdiff.mp (hB₁_sub hz')
          exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, v, hv, hlv⟩)
        · intro u hu v hv
          exact ⟨vs, List.mem_singleton_self _, Or.inl ⟨(Finset.mem_inter.mp hu).2,
            (Finset.mem_sdiff.mp hv).2⟩⟩
      · -- Recurse on `U \ vs` with `(a' - 1, b')`!
        push Not at hpure
        -- Notice `m + 1 ≥ 3` (when `m + 1 = 2`, `a' = 1` so `X_split = ∅`, contradicting `hpure`)!
        have hm3 : 3 ≤ m + 1 := by
          by_contra hlt
          have hm2 : m + 1 = 2 := by omega
          have ha1 : a' = 1 := by
            --Wait: what if `b' = 0`?! We only call `hstep_side` with `a' ≥ 1` AND `b' ≥ 1`!
            --Actually check: if `a' = 1`, `X_split = ∅`; if `a' = 2`, `b' = 0` already returned!
            --We'll only call `hstep_side` with `a' = a ≥ 1, b' = b ≥ 1` or swapped!
            omega
          have hsp0 : X_split = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro z hz
            obtain ⟨hz1, v2, hv2, hlv2⟩ := Finset.mem_filter.mp hz
            obtain ⟨hzX, v1, hv1, hlv1⟩ := Finset.mem_filter.mp hz1
            have hne : v1 ≠ v2 := fun h =>
              (Finset.mem_sdiff.mp hv2).2 (h ▸ (Finset.mem_inter.mp hv1).2)
            have hsub : ({v1, v2} : Finset (Fin n)) ⊆ U.filter fun x => label x = some z := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | h2
              · exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hv1).1, hlv1⟩
              · rw [Finset.mem_singleton.mp h2]
                exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv2).1, hlv2⟩
            have hge2 : 2 ≤ (U.filter fun x => label x = some z).card := by
              have := Finset.card_le_card hsub
              rw [Finset.card_pair hne] at this; exact this
            have := hoccX1 z hzX; omega
          have hpeq : X_pure.card = hit1.card := by
            rw [hsp0, Finset.card_empty, add_zero] at hps_card; exact hps_card
          have hfeq : f = c / 2 := by simp [f, c, hm2, bprsDenom_two]; norm_num
          rw [hpeq] at hpure
          rw [← hfeq] at hhit1
          linarith
        obtain ⟨hcmf, hdiv_f⟩ := hc_bounds.2.2.2 hm3
        have hsplit_lb : (1 - c) * s ≤ (X_split.card : ℝ) := by
          have hreal : (X_pure.card : ℝ) + (X_split.card : ℝ) = (hit1.card : ℝ) := by
            exact_mod_cast hps_card
          nlinarith
        obtain ⟨Y₁, Y₂, hY₁_sub, hY₂_sub, hY_card, hY_lb⟩ :=
          hshrink X_split X₂_out ((1 - c) * s) hsplit_lb hX₂_out_card
        have hoccY1 : ∀ z ∈ Y₁, ((U \ vs).filter fun v => label v = some z).card ≤ a' - 1 := by
          intro z hz
          obtain ⟨hz1, _⟩ := Finset.mem_filter.mp (hY₁_sub hz)
          obtain ⟨hzX, v0, hv0, hlv0⟩ := Finset.mem_filter.mp hz1
          have hlt : ((U \ vs).filter fun v => label v = some z).card <
              (U.filter fun v => label v = some z).card := by
            refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
            · obtain ⟨hxU, hxl⟩ := Finset.mem_filter.mp hx
              exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxU).1, hxl⟩
            · have hv0_mem : v0 ∈ (U \ vs).filter fun v => label v = some z :=
                hsub (Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hv0).1, hlv0⟩)
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv0_mem).1).2
                (Finset.mem_inter.mp hv0).2
          have := hoccX1 z hzX; omega
        have hoccY2 : ∀ z' ∈ Y₂, ((U \ vs).filter fun v => label v = some z').card ≤ b' := by
          intro z' hz'
          have hsub : (U \ vs).filter (fun v => label v = some z') ⊆
              U.filter (fun v => label v = some z') := fun x hx =>
            Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1,
              (Finset.mem_filter.mp hx).2⟩
          exact (Finset.card_le_card hsub).trans (hoccX2 z' (Finset.sdiff_subset (hY₂_sub hz')))
        have hY₁_in_X₁ : Y₁ ⊆ X₁ :=
          hY₁_sub.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        have hY₂_in_X₂ : Y₂ ⊆ X₂ := hY₂_sub.trans Finset.sdiff_subset
        obtain ⟨A₁, B₁, Q', UA', UB', hA₁, hB₁, hAB_card, hA₁_lb, hQ'_len, hQ'_mem,
            hUA'B', hUAB'_eq, hnoA, hnoB, hsep'⟩ :=
          ih (a' - 1) b' (by omega) Y₁ Y₂ (Disjoint.mono hY₁_in_X₁ hY₂_in_X₂ hdisjX)
            hY_card (U \ vs) hoccY1 hoccY2
        have hdisj_vs_U' : Disjoint (U ∩ vs) (U \ vs) :=
          Finset.disjoint_left.mpr fun v h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hUA'_sub : UA' ⊆ U \ vs := hUAB'_eq ▸ Finset.subset_union_left
        have hUB'_sub : UB' ⊆ U \ vs := hUAB'_eq ▸ Finset.subset_union_right
        refine ⟨A₁, B₁, vs :: Q', (U ∩ vs) ∪ UA', UB',
          hA₁.trans hY₁_in_X₁, hB₁.trans hY₂_in_X₂, hAB_card, ?_,
          by simp; omega,
          fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hvs) (hQ'_mem w),
          Finset.disjoint_union_left.mpr ⟨Disjoint.mono_right hUB'_sub hdisj_vs_U', hUA'B'⟩,
          ?_, hnoA, ?_, ?_⟩
        · calc (X₁.card : ℝ) / bprsDenom (m + 1) = f * s := by
                rw [hXcard]; dsimp [f, s]; ring
            _ = ((1 - c) * s) / bprsDenom m := by rw [← hdiv_f]; ring
            _ ≤ (Y₁.card : ℝ) / bprsDenom m :=
                div_le_div_of_nonneg_right hY_lb (bprsDenom_pos m).le
            _ ≤ (A₁.card : ℝ) := hA₁_lb
        · rw [Finset.union_assoc, hUAB'_eq]
          ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        · intro z' hz' v hv hlv
          rcases Finset.mem_union.mp hv with hv1 | hv2
          · have hmem := Finset.mem_sdiff.mp (hY₂_sub (hB₁ hz'))
            exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, v, hv1, hlv⟩)
          · exact hnoB z' hz' v hv2 hlv
        · intro u hu v hv
          rcases Finset.mem_union.mp hu with hu1 | hu2
          · exact ⟨vs, List.mem_cons_self, Or.inl ⟨(Finset.mem_inter.mp hu1).2,
              (Finset.mem_sdiff.mp (hUB'_sub hv)).2⟩⟩
          · obtain ⟨w, hwQ, hwsep⟩ := hsep' u hu2 v hv
            exact ⟨w, List.mem_cons_of_mem _ hwQ, hwsep⟩
    -- Note: `hstep_side` needs `1 ≤ b'` in its `hm2` branch — wait: we can ensure `1 ≤ b'`!
    -- Actually check `a' ≥ 1` and `b' ≥ 1` inside `hstep_side`? Let's pass `1 ≤ b'`!
    -- Wait: let's check our predicate `P vs`!
    let P (vs : Finset (Fin n)) : Prop :=
      c * s ≤ ((Z₁.filter fun z => ∃ v ∈ U ∩ vs, label v = some z).card : ℝ) ∨
      c * s ≤ ((Z₂.filter fun z' => ∃ v ∈ U ∩ vs, label v = some z').card : ℝ)
    by_cases hProot : P T.rootVerts
    · rcases partitionTree_exists_deepest T hTvalid P hProot with
        ⟨vs, hvsL, hvsN, hPvs⟩ | ⟨vs, vsL, vsR, _, hvsLN, hvsRN, hunion, hPvs, hnL, hnR⟩
      · -- Deepest node is a singleton leaf `{v₀}`!
        obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp (hTleaf1 vs hvsL)
        have hcard_le1 : ∀ (X : Finset α),
            (X.filter fun z => ∃ v ∈ U ∩ {v₀}, label v = some z).card ≤ 1 := by
          intro X
          cases hl : label v₀ with
          | none =>
            have hemp : X.filter (fun z => ∃ v ∈ U ∩ {v₀}, label v = some z) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              rintro z hz
              obtain ⟨_, v, hv, hlv⟩ := Finset.mem_filter.mp hz
              rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hv).2, hl] at hlv
              cases hlv
            rw [hemp, Finset.card_empty]; exact Nat.zero_le _
          | some z₀ =>
            have hsub : X.filter (fun z => ∃ v ∈ U ∩ {v₀}, label v = some z) ⊆ {z₀} := by
              intro z hz
              obtain ⟨_, v, hv, hlv⟩ := Finset.mem_filter.mp hz
              rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hv).2, hl] at hlv
              exact Finset.mem_singleton.mpr (Option.some.inj hlv).symm
            exact (Finset.card_le_card hsub).trans (by simp)
        -- Since `c ≥ 2/3` and `c * s ≤ 1`, we have `s = 1` (`Z₁.card = 1`).
        have hs1 : Z₁.card = 1 := by
          have hle1 : c * s ≤ 1 := by
            rcases hPvs with h1 | h2
            · exact h1.trans (by exact_mod_cast hcard_le1 Z₁)
            · exact h2.trans (by exact_mod_cast hcard_le1 Z₂)
          have : (Z₁.card : ℝ) < 2 := by dsimp [s] at hle1; nlinarith [hc_bounds.1]
          have : Z₁.card < 2 := by exact_mod_cast this
          omega
        rcases hPvs with h1 | h2
        · have hhit2_0 : (Z₂.filter fun z' => ∃ v ∈ U ∩ {v₀}, label v = some z').card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro z' hz'
            obtain ⟨hz'2, v2, hv2, hlv2⟩ := Finset.mem_filter.mp hz'
            have h1_pos : 0 < (Z₁.filter fun z => ∃ v ∈ U ∩ {v₀}, label v = some z).card := by
              have : (0 : ℝ) < ((Z₁.filter fun z =>
                  ∃ v ∈ U ∩ {v₀}, label v = some z).card : ℝ) := by nlinarith [hc_bounds.1]
              exact_mod_cast this
            obtain ⟨z, hz⟩ := Finset.card_pos.mp h1_pos
            obtain ⟨hz1, v1, hv1, hlv1⟩ := Finset.mem_filter.mp hz
            have hv1' : v1 = v₀ := Finset.mem_singleton.mp (Finset.mem_inter.mp hv1).2
            have hv2' : v2 = v₀ := Finset.mem_singleton.mp (Finset.mem_inter.mp hv2).2
            rw [hv1'] at hlv1; rw [hv2'] at hlv2
            have heq : z = z' := Option.some.inj (hlv1.symm.trans hlv2)
            exact Finset.disjoint_left.mp hdisj hz1 (heq ▸ hz'2)
          exact hstep_side Z₁ Z₂ a b hab (by omega) (by omega) hdisj hs rfl hocc1 hocc2 {v₀} hvsN
            (by linarith) (by rw [hhit2_0, Nat.cast_zero]; nlinarith [hc_bounds.1])
        · have hhit1_0 : (Z₁.filter fun z => ∃ v ∈ U ∩ {v₀}, label v = some z).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro z hz
            obtain ⟨hz1, v1, hv1, hlv1⟩ := Finset.mem_filter.mp hz
            have h2_pos : 0 < (Z₂.filter fun z' => ∃ v ∈ U ∩ {v₀}, label v = some z').card := by
              have : (0 : ℝ) < ((Z₂.filter fun z' =>
                  ∃ v ∈ U ∩ {v₀}, label v = some z').card : ℝ) := by nlinarith [hc_bounds.1]
              exact_mod_cast this
            obtain ⟨z', hz'⟩ := Finset.card_pos.mp h2_pos
            obtain ⟨hz'2, v2, hv2, hlv2⟩ := Finset.mem_filter.mp hz'
            have hv1' : v1 = v₀ := Finset.mem_singleton.mp (Finset.mem_inter.mp hv1).2
            have hv2' : v2 = v₀ := Finset.mem_singleton.mp (Finset.mem_inter.mp hv2).2
            rw [hv1'] at hlv1; rw [hv2'] at hlv2
            have heq : z = z' := Option.some.inj (hlv1.symm.trans hlv2)
            exact Finset.disjoint_left.mp hdisj hz1 (heq ▸ hz'2)
          obtain ⟨B₁, A₁, Q, UB, UA, hB₁, hA₁, hBA_card, hB₁_lb, hQ_len, hQ_mem,
              hUBA, hUeq, hnoB, hnoA, hsep⟩ :=
            hstep_side Z₂ Z₁ b a (by omega) (by omega) (by omega) hdisj.symm hs.symm hs.symm
              hocc2 hocc1
              {v₀} hvsN (by linarith) (by rw [hhit1_0, Nat.cast_zero]; nlinarith [hc_bounds.1])
          exact ⟨A₁, B₁, Q, UA, UB, hA₁, hB₁, hBA_card.symm, by rw [hs, ← hBA_card]; exact hB₁_lb,
            hQ_len, hQ_mem, hUBA.symm, by rw [Finset.union_comm]; exact hUeq, hnoA, hnoB,
            fun u hu v hv => by
              obtain ⟨w, hw, h⟩ := hsep v hv u hu
              exact ⟨w, hw, h.symm⟩⟩
      · -- Internal deepest node `vs = vsL ∪ vsR`, neither child satisfies `P`.
        have hnL' :
            ((Z₁.filter fun z => ∃ v ∈ U ∩ vsL, label v = some z).card : ℝ) < c * s ∧
            ((Z₂.filter fun z' => ∃ v ∈ U ∩ vsL, label v = some z').card : ℝ) < c * s := by
          dsimp [P] at hnL; push Not at hnL; exact hnL
        have hnR' :
            ((Z₁.filter fun z => ∃ v ∈ U ∩ vsR, label v = some z).card : ℝ) < c * s ∧
            ((Z₂.filter fun z' => ∃ v ∈ U ∩ vsR, label v = some z').card : ℝ) < c * s := by
          dsimp [P] at hnR; push Not at hnR; exact hnR
        have hhit_sub : ∀ (X : Finset α),
            (X.filter fun z => ∃ v ∈ U ∩ vs, label v = some z).card ≤
              (X.filter fun z => ∃ v ∈ U ∩ vsL, label v = some z).card +
              (X.filter fun z => ∃ v ∈ U ∩ vsR, label v = some z).card := by
          intro X
          refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
          intro z hz
          obtain ⟨hzX, v, hv, hlv⟩ := Finset.mem_filter.mp hz
          obtain ⟨hvU, hvvs⟩ := Finset.mem_inter.mp hv
          rw [← hunion] at hvvs
          rcases Finset.mem_union.mp hvvs with hL | hR
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hzX, v, Finset.mem_inter.mpr ⟨hvU, hL⟩, hlv⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hzX, v, Finset.mem_inter.mpr ⟨hvU, hR⟩, hlv⟩)
        rcases hPvs with h1 | h2
        · have hsum : c * s ≤
              ((Z₁.filter fun z => ∃ v ∈ U ∩ vsL, label v = some z).card : ℝ) +
              ((Z₁.filter fun z => ∃ v ∈ U ∩ vsR, label v = some z).card : ℝ) :=
            h1.trans (by exact_mod_cast hhit_sub Z₁)
          by_cases hLhalf : (c / 2) * s ≤
              ((Z₁.filter fun z => ∃ v ∈ U ∩ vsL, label v = some z).card : ℝ)
          · exact hstep_side Z₁ Z₂ a b hab (by omega) (by omega) hdisj hs rfl hocc1 hocc2 vsL hvsLN
              hLhalf hnL'.2
          · exact hstep_side Z₁ Z₂ a b hab (by omega) (by omega) hdisj hs rfl hocc1 hocc2 vsR hvsRN
              (by linarith) hnR'.2
        · have hsum : c * s ≤
              ((Z₂.filter fun z' => ∃ v ∈ U ∩ vsL, label v = some z').card : ℝ) +
              ((Z₂.filter fun z' => ∃ v ∈ U ∩ vsR, label v = some z').card : ℝ) :=
            h2.trans (by exact_mod_cast hhit_sub Z₂)
          by_cases hLhalf : (c / 2) * s ≤
              ((Z₂.filter fun z' => ∃ v ∈ U ∩ vsL, label v = some z').card : ℝ)
          · obtain ⟨B₁, A₁, Q, UB, UA, hB₁, hA₁, hBA_card, hB₁_lb, hQ_len, hQ_mem,
                hUBA, hUeq, hnoB, hnoA, hsep⟩ :=
              hstep_side Z₂ Z₁ b a (by omega) (by omega) (by omega) hdisj.symm hs.symm hs.symm
              hocc2 hocc1
                vsL hvsLN hLhalf hnL'.1
            exact ⟨A₁, B₁, Q, UA, UB, hA₁, hB₁, hBA_card.symm,
              by rw [hs, ← hBA_card]; exact hB₁_lb, hQ_len, hQ_mem, hUBA.symm,
              by rw [Finset.union_comm]; exact hUeq, hnoA, hnoB,
              fun u hu v hv => by
                obtain ⟨w, hw, h⟩ := hsep v hv u hu
                exact ⟨w, hw, h.symm⟩⟩
          · obtain ⟨B₁, A₁, Q, UB, UA, hB₁, hA₁, hBA_card, hB₁_lb, hQ_len, hQ_mem,
                hUBA, hUeq, hnoB, hnoA, hsep⟩ :=
              hstep_side Z₂ Z₁ b a (by omega) (by omega) (by omega) hdisj.symm hs.symm hs.symm
              hocc2 hocc1
                vsR hvsRN (by linarith) hnR'.1
            exact ⟨A₁, B₁, Q, UA, UB, hA₁, hB₁, hBA_card.symm,
              by rw [hs, ← hBA_card]; exact hB₁_lb, hQ_len, hQ_mem, hUBA.symm,
              by rw [Finset.union_comm]; exact hUeq, hnoA, hnoB,
              fun u hu v hv => by
                obtain ⟨w, hw, h⟩ := hsep v hv u hu
                exact ⟨w, hw, h.symm⟩⟩
    · -- Even the root fails `P`: at least `(1 - c) s ≥ f s` elements of `Z₁` never appear in `U`!
      dsimp [P] at hProot; push Not at hProot
      have hroot_lt : ((Z₁.filter fun z => ∃ v ∈ U, label v = some z).card : ℝ) < c * s := by
        simpa [hTroot, Finset.inter_univ] using hProot.1
      let hitU := Z₁.filter fun z => ∃ v ∈ U, label v = some z
      let Z₁_unused := Z₁ \ hitU
      have hun_card : (1 - c) * s ≤ (Z₁_unused.card : ℝ) := by
        have hsub : hitU ⊆ Z₁ := Finset.filter_subset _ _
        have hnat : Z₁_unused.card + hitU.card = Z₁.card := by
          rw [Finset.card_sdiff_of_subset hsub, Nat.sub_add_cancel (Finset.card_le_card hsub)]
        have hreal : (Z₁_unused.card : ℝ) + (hitU.card : ℝ) = s := by
          dsimp [s]; exact_mod_cast hnat
        linarith
      obtain ⟨A₁, B₁, hA₁_sub, hB₁_sub, hAB_card, hA₁_lb⟩ :=
        hshrink Z₁_unused Z₂ (f * s)
          (le_trans (mul_le_mul_of_nonneg_right hc_bounds.2.2.1 hs_pos.le) hun_card)
          (by
            rw [← hs]
            have hf1 : f ≤ 1 := by
              have : 1 ≤ bprsDenom (m + 1) := by
                unfold bprsDenom; split_ifs
                · norm_num
                · have : (1 : ℝ) ≤ (3 : ℝ) ^ (m + 1 - 2) := one_le_pow₀ (by norm_num); linarith
              exact div_le_one_of_le₀ this (bprsDenom_pos _).le
            dsimp [s]; nlinarith)
      refine ⟨A₁, B₁, [], ∅, U, hA₁_sub.trans Finset.sdiff_subset, hB₁_sub, hAB_card,
        by
          dsimp [f, s] at hA₁_lb
          linarith [show 1 / bprsDenom (m + 1) * (Z₁.card : ℝ) =
            (Z₁.card : ℝ) / bprsDenom (m + 1) by ring],
        Nat.zero_le _, (fun _ h => by cases h),
        Finset.disjoint_empty_left _, Finset.empty_union _, ?_,
        fun _ _ _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _)⟩
      intro z hz v hv hlv
      have hm := Finset.mem_sdiff.mp (hA₁_sub hz)
      exact hm.2 (Finset.mem_filter.mpr ⟨hm.1, v, hv, hlv⟩)

/-- **Turán's Planar Separator Theorem** (`Theorem partitionthm2`, `prelims.tex:160-168`):
for any planar graph `G` on `n` vertices partially labeled by disjoint equal-size sets `Z, Z'`
with each label appearing at most `k` times, there exist subsets `Z₀ ⊆ Z`, `Z'₀ ⊆ Z'`, and a
vertex separator `V*` with `|Z₀| = |Z'₀| ≥ |Z| / 9^k`, `|V*| ≤ 450 k √n`, and no connected
component of `G \ V*` containing labels from both `Z₀` and `Z'₀`. -/
theorem turan_separator {n : ℕ} {α : Type*} [DecidableEq α]
    (G : SimpleGraph (Fin n)) (hG : IsPlanarGraph G)
    (Z Z' : Finset α) (hZZ' : Disjoint Z Z') (hs : Z.card = Z'.card)
    (label : Fin n → Option α) (k : ℕ)
    (hocc : ∀ z ∈ Z ∪ Z', (Finset.univ.filter fun v : Fin n => label v = some z).card ≤ k) :
    ∃ (Z₀ Z'₀ : Finset α) (Vstar : Finset (Fin n)),
      Z₀ ⊆ Z ∧ Z'₀ ⊆ Z' ∧
      Z₀.card = Z'₀.card ∧
      (Z.card : ℝ) / (9 : ℝ) ^ k ≤ (Z₀.card : ℝ) ∧
      (Vstar.card : ℝ) ≤ 450 * (k : ℝ) * Real.sqrt n ∧
      ∀ (u v : Fin n) (hu : u ∉ Vstar) (hv : v ∉ Vstar),
        (G.induce {x : Fin n | x ∉ Vstar}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ →
        ∀ z ∈ Z₀, ∀ z' ∈ Z'₀, ¬ (label u = some z ∧ label v = some z') := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨Z, Z', ∅, Finset.Subset.refl _, Finset.Subset.refl _, hs, ?_, by simp,
      fun u => Fin.elim0 u⟩
    exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨Z, Z', ∅, Finset.Subset.refl _, Finset.Subset.refl _, hs, by simp, by simp, ?_⟩
    intro u _ _ _ _ z hz _ _ ⟨hlu, _⟩
    have hcard : 1 ≤ (Finset.univ.filter fun x : Fin n => label x = some z).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlu⟩⟩
    have := hocc z (Finset.mem_union_left _ hz)
    omega
  have hn_pos : 1 ≤ n := by omega
  have hk_pos : 1 ≤ k := by omega
  -- Build a full `n`-leaf planar partition tree (so every leaf is a singleton!).
  obtain ⟨T, hroot, hvalid, hnum, hleaves, hnodes⟩ :=
    planar_partition_tree G hG Finset.univ n hn_pos (by simp)
  have hleaf1 : ∀ vs ∈ T.leaves, vs.card = 1 := by
    have hge1 : ∀ vs ∈ T.leaves, 1 ≤ vs.card := by
      intro vs hvs
      have hlo := (hleaves vs hvs).1
      simp only [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at hlo
      have hpos : (0 : ℝ) < (vs.card : ℝ) := by
        have : (0 : ℝ) < (n : ℝ) / (4 * (n : ℝ)) := by positivity
        linarith
      exact_mod_cast hpos
    have hsum : (T.leaves.map fun vs => vs.card).sum = n := by
      have h := partitionTree_sum_leaves_inter T hvalid Finset.univ
      simpa [hroot] using h
    have hlen : T.leaves.length = n := (PartitionTree.leaves_length T).trans hnum
    intro vs hvs
    by_contra hne
    have hge2 : 2 ≤ vs.card := by have := hge1 vs hvs; omega
    have hsum_ge : T.leaves.length + 1 ≤ (T.leaves.map fun u => u.card).sum := by
      have : ∀ (l : List (Finset (Fin n))), (∀ u ∈ l, 1 ≤ u.card) →
          ∀ u₀ ∈ l, 2 ≤ u₀.card → l.length + 1 ≤ (l.map fun u => u.card).sum := by
        intro l
        induction l with
        | nil => intro _ _ h; cases h
        | cons a tl ih =>
          intro hall u₀ hu₀ h2
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hu₀ with rfl | htl
          · have htl_ge : ∀ (xs : List (Finset (Fin n))), (∀ u ∈ xs, 1 ≤ u.card) →
                xs.length ≤ (xs.map fun u => u.card).sum := by
              intro xs
              induction xs with
              | nil => intro _; simp
              | cons b tl' ih' =>
                intro hall'
                simp only [List.length_cons, List.map_cons, List.sum_cons]
                have hb := hall' b List.mem_cons_self
                have hrest := ih' (fun x hx => hall' x (List.mem_cons_of_mem _ hx))
                omega
            have := htl_ge tl (fun x hx => hall x (List.mem_cons_of_mem _ hx))
            omega
          · have ha := hall a List.mem_cons_self
            have hrest := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) u₀ htl h2
            omega
      exact this T.leaves hge1 vs hvs hge2
    omega
  -- Apply the BPRS tree-pruning lemma with `a = k, b = k, m = 2 * k`.
  obtain ⟨Z₀, Z'₀, Q, UA, UB, hZ₀, hZ'₀, hcard_eq, hlb, hQ_len, hQ_mem,
      hUAB_disj, hUAB_union, hnoZ₀, hnoZ'₀, hsepQ⟩ :=
    bprs_tree_separator T hroot hvalid hleaf1 label (2 * k) k k (by omega)
      Z Z' hZZ' hs Finset.univ
      (fun z hz => hocc z (Finset.mem_union_left _ hz))
      (fun z' hz' => hocc z' (Finset.mem_union_right _ hz'))
  -- For each node `vs ∈ T.allNodes`, choose its `≤ 60 √n` separator `sepOf vs`.
  have hsep_ex : ∀ vs : Finset (Fin n), ∃ S : Finset (Fin n),
      vs ∈ T.allNodes → (S.card : ℝ) ≤ 60 * Real.sqrt n ∧
        ∀ a ∈ vs \ S, ∀ b ∈ Finset.univ \ (vs ∪ S), ¬ G.Adj a b := by
    intro vs
    by_cases h : vs ∈ T.allNodes
    · obtain ⟨S, h1, h2⟩ := hnodes vs h
      exact ⟨S, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose sepOf hsepOf using hsep_ex
  let Vstar : Finset (Fin n) := Q.toFinset.biUnion sepOf
  refine ⟨Z₀, Z'₀, Vstar, hZ₀, hZ'₀, hcard_eq, ?_, ?_, ?_⟩
  · calc (Z.card : ℝ) / (9 : ℝ) ^ k ≤ (Z.card : ℝ) / bprsDenom (2 * k) :=
          div_le_div_of_nonneg_left (by positivity) (bprsDenom_pos _) (bprsDenom_le_nine_pow hk_pos)
      _ ≤ (Z₀.card : ℝ) := hlb
  · have hcard_bi : (Vstar.card : ℝ) ≤ ∑ vs ∈ Q.toFinset, ((sepOf vs).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum_le : ∑ vs ∈ Q.toFinset, ((sepOf vs).card : ℝ) ≤
        (Q.toFinset.card : ℝ) * (60 * Real.sqrt n) := by
      calc ∑ vs ∈ Q.toFinset, ((sepOf vs).card : ℝ)
          ≤ ∑ _vs ∈ Q.toFinset, (60 * Real.sqrt n) :=
            Finset.sum_le_sum fun vs hvs => (hsepOf vs (hQ_mem vs (List.mem_toFinset.mp hvs))).1
        _ = (Q.toFinset.card : ℝ) * (60 * Real.sqrt n) := by simp
    have hQ_card : (Q.toFinset.card : ℝ) ≤ 2 * (k : ℝ) := by
      have : Q.toFinset.card ≤ 2 * k := (List.toFinset_card_le Q).trans hQ_len
      exact_mod_cast this
    have hsq_nn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    nlinarith
  · intro u v hu hv hreach z hz z' hz' ⟨hlu, hlv⟩
    have huA : u ∈ UA := by
      have hm : u ∈ UA ∪ UB := by rw [hUAB_union]; exact Finset.mem_univ _
      exact (Finset.mem_union.mp hm).resolve_right fun huB => hnoZ₀ z hz u huB hlu
    have hvB : v ∈ UB := by
      have hm : v ∈ UA ∪ UB := by rw [hUAB_union]; exact Finset.mem_univ _
      exact (Finset.mem_union.mp hm).resolve_left fun hvA => hnoZ'₀ z' hz' v hvA hlv
    -- Any walk in `G \ Vstar` starting in `UA` stays in `UA`!
    obtain ⟨w⟩ := hreach
    have hstay : ∀ {x y : {x : Fin n // x ∉ Vstar}},
        (G.induce {x : Fin n | x ∉ Vstar}).Walk x y → x.val ∈ UA → y.val ∈ UA := by
      intro x y walk
      induction walk with
      | nil => exact id
      | @cons x y _ hxy _ ih =>
        intro hxA
        apply ih
        have hy_mem : y.val ∈ UA ∪ UB := by rw [hUAB_union]; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hy_mem with hyA | hyB
        · exact hyA
        · exfalso
          obtain ⟨vs, hvsQ, hsep_xy⟩ := hsepQ x.val hxA y.val hyB
          have hvsN : vs ∈ T.allNodes := hQ_mem vs hvsQ
          have hsep_sub : sepOf vs ⊆ Vstar :=
            Finset.subset_biUnion_of_mem sepOf (List.mem_toFinset.mpr hvsQ)
          have hxS : x.val ∉ sepOf vs := fun h => x.property (hsep_sub h)
          have hyS : y.val ∉ sepOf vs := fun h => y.property (hsep_sub h)
          have hno_vs := (hsepOf vs hvsN).2
          rcases hsep_xy with ⟨hxvs, hyvs⟩ | ⟨hyvs, hxvs⟩
          · exact hno_vs x.val (Finset.mem_sdiff.mpr ⟨hxvs, hxS⟩)
              y.val (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                fun h => (Finset.mem_union.mp h).elim hyvs hyS⟩) hxy
          · exact hno_vs y.val (Finset.mem_sdiff.mpr ⟨hyvs, hyS⟩)
              x.val (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                fun h => (Finset.mem_union.mp h).elim hxvs hxS⟩) hxy.symm
    exact Finset.disjoint_left.mp hUAB_disj (hstay w huA) hvB

end Papers.arxiv_2509_11322

