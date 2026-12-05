module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takatora Suzuki and Momoko Hayamizu, "Which Phylogenetic Networks are Level-k Networks with
Additional Arcs? Structure and Algorithms", arXiv:2505.11947 (v1),
https://arxiv.org/abs/2505.11947v1. Original paper copyright (c) 2025 Takatora Suzuki and Momoko
Hayamizu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2505_11947/README.md.
-/

public import Papers.arxiv_2505_11947.TrailSeq

/-!
# Minimal-Support-Network Trail 0-1 Sequences (Padovan and Perrin Counts)

Minimal `𝒜`-admissible 0-1 sequences (`FenceBSeq`, `CrownBSeq`), forbidden-`111` characterizations,
and exact Padovan and Perrin cardinality formulas (`arXiv:2505.11947v1`).

## Main declarations

- `FenceBSeq`, `CrownBSeq`, `fenceBSeq_iff`, `crownBSeq_iff`, `card_fenceBSeq`, `card_crownBSeq`

## Source correspondence

- `takatora-counting.tex`: Sec. 4.2, Eq. `(5)` &
  Thm. `\ref{thm:counting by padovan, perrin}`.
-/

public section

namespace Papers.arxiv_2505_11947

open Digraph Finset Function

/-! ### 4. Minimal-Support-Network Sequence Families (`ℬ`, Padovan and Perrin Counts) -/

/-- `ℬ`-admissible (minimal `𝒜`-admissible) 0-1 sequence on a fence of length `m`. -/
def FenceBSeq (m : ℕ) (b : Fin m → Bool) : Prop := Minimal (FenceASeq m) b
lemma fenceBSeq_def (m : ℕ) (b : Fin m → Bool) : FenceBSeq m b = Minimal (FenceASeq m) b := by rfl
/-- Every `FenceBSeq m` sequence satisfies `FenceASeq m`. -/
theorem FenceBSeq.fenceASeq {m : ℕ} {b : Fin m → Bool} (hb : FenceBSeq m b) : FenceASeq m b :=
  hb.prop

/-- `ℬ`-admissible (minimal `𝒜`-admissible) 0-1 sequence on a crown of length `m`. -/
def CrownBSeq (m : ℕ) (b : Fin m → Bool) : Prop := Minimal (CrownASeq m) b
lemma crownBSeq_def (m : ℕ) (b : Fin m → Bool) : CrownBSeq m b = Minimal (CrownASeq m) b := by rfl
/-- Every `CrownBSeq m` sequence satisfies `CrownASeq m`. -/
theorem CrownBSeq.crownASeq {m : ℕ} {b : Fin m → Bool} (hb : CrownBSeq m b) : CrownASeq m b :=
  hb.prop

/-- Decidability of `FenceBSeq m`. -/
instance instDecidablePredFenceBSeq (m : ℕ) : DecidablePred (FenceBSeq m) := fun b ↦
  decidable_of_iff (FenceASeq m b ∧ ∀ b' : Fin m → Bool, FenceASeq m b' →
      (∀ i : Fin m, b' i = true → b i = true) → b = b')
    (by rw [fenceBSeq_def, minimal_iff]; exact and_congr_right fun _ ↦
      ⟨fun h b' hb' hle ↦ h b' hb' (le_bool_fun_iff.mp hle),
        fun h b' hb' hle ↦ h hb' (le_bool_fun_iff.mpr hle)⟩)

/-- Decidability of `CrownBSeq m`. -/
instance instDecidablePredCrownBSeq (m : ℕ) : DecidablePred (CrownBSeq m) := fun b ↦
  decidable_of_iff (CrownASeq m b ∧ ∀ b' : Fin m → Bool, CrownASeq m b' →
      (∀ i : Fin m, b' i = true → b i = true) → b = b')
    (by rw [crownBSeq_def, minimal_iff]; exact and_congr_right fun _ ↦
      ⟨fun h b' hb' hle ↦ h b' hb' (le_bool_fun_iff.mp hle),
        fun h b' hb' hle ↦ h hb' (le_bool_fun_iff.mpr hle)⟩)

/-- Forbidden-`111` characterization of `FenceBSeq m` for `1 ≤ m`. -/
theorem fenceBSeq_iff {m : ℕ} (hm : 1 ≤ m) {b : Fin m → Bool} :
    FenceBSeq m b ↔ FenceASeq m b ∧
      ∀ i : ℕ, (hi : i + 2 < m) →
        ¬ (b ⟨i, by omega⟩ = true ∧ b ⟨i + 1, by omega⟩ = true ∧ b ⟨i + 2, hi⟩ = true) := by
  rw [fenceBSeq_def, minimal_iff]
  refine and_congr_right fun hA ↦ ⟨fun hmin i hi ⟨hb0, hb1, hb2⟩ ↦ ?_, fun hno b' hA' hle ↦ ?_⟩
  · let idx : Fin m := ⟨i + 1, by omega⟩; let b' : Fin m → Bool := Function.update b idx false
    have hA' : FenceASeq m b' := ⟨fun _ ↦ ⟨
        by simpa [b', show (⟨0, hm⟩ : Fin m) ≠ idx from Fin.ne_of_val_ne (by dsimp [idx]; omega)]
          using (hA.1 hm).1,
        by simpa [b', show (⟨m - 1, by omega⟩ : Fin m) ≠ idx from
          Fin.ne_of_val_ne (by dsimp [idx]; omega)] using (hA.1 hm).2⟩, fun j hj ↦ by
      by_cases hji : j = i
      · subst hji; exact .inl (by dsimp [b']; rw [Function.update_of_ne
          (Fin.ne_of_val_ne (by dsimp [idx]; omega))]; exact hb0)
      · by_cases hji1 : j = i + 1
        · subst hji1; exact .inr (by dsimp [b']; rw [Function.update_of_ne
            (Fin.ne_of_val_ne (by dsimp [idx]; omega))]; exact hb2)
        · dsimp only [b']; rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [idx]; omega)),
            Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [idx]; omega))]; exact hA.2 j hj⟩
    have hge := congrFun (hmin hA' (le_bool_fun_iff.mpr fun j hj ↦ by
      by_cases hjeq : j = idx <;> [subst hjeq; simpa [b', hjeq] using hj]; simp [b'] at hj)) idx
    simp only [b', Function.update_self] at hge; rw [hb1] at hge; cases hge
  · refine le_antisymm (le_bool_fun_iff.mpr fun ⟨j, hj⟩ hbj ↦ by_contra fun hnb' ↦ ?_) hle
    have hb'f : b' ⟨j, hj⟩ = false := Bool.eq_false_iff.mpr hnb'
    have hj0 : j ≠ 0 := fun h0 ↦ by subst h0; rw [(hA'.1 hm).1] at hb'f; cases hb'f
    have hjm : j ≠ m - 1 := fun hm' ↦ by subst hm'; rw [(hA'.1 hm).2] at hb'f; cases hb'f
    have hj_prev : b' ⟨j - 1, by omega⟩ = true := (hA'.2 (j - 1) (by omega)).resolve_right (by
      rw [show (⟨j - 1 + 1, by omega⟩ : Fin m) = ⟨j, hj⟩ by ext; dsimp; omega, hb'f]; decide)
    have hj_next : b' ⟨j + 1, by omega⟩ = true :=
      (hA'.2 j (by omega)).resolve_left (by simp [hb'f])
    have hle' := le_bool_fun_iff.mp hle
    exact hno (j - 1) (by omega) ⟨hle' _ hj_prev,
      by rwa [show (⟨j - 1 + 1, by omega⟩ : Fin m) = ⟨j, hj⟩ from Fin.ext (by dsimp; omega)],
      by rw [show (⟨j - 1 + 2, by omega⟩ : Fin m) = ⟨j + 1, by omega⟩ from
          Fin.ext (by dsimp; omega)]; exact hle' _ hj_next⟩

theorem crownBSeq_iff_of_three_le {m : ℕ} (hm : 3 ≤ m) {b : Fin m → Bool} :
    CrownBSeq m b ↔ CrownASeq m b ∧ ∀ i : Fin m, ¬ (b i = true ∧
      b ⟨(i.1 + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩ = true ∧
      b ⟨(i.1 + 2) % m, Nat.mod_lt _ (Fin.pos i)⟩ = true) := by
  rw [crownBSeq_def, minimal_iff]
  refine and_congr_right fun hA ↦ ⟨fun hmin i ⟨hb0, hb1, hb2⟩ ↦ ?_, fun hno b' hA' hle ↦ ?_⟩
  · let idx : Fin m := cycNext i; let b' : Fin m → Bool := Function.update b idx false
    have hA' : CrownASeq m b' := fun k ↦ by
      change b' k = true ∨ b' (cycNext k) = true
      by_cases hki : k = i
      · subst hki; exact .inl (by dsimp [b']; rw [Function.update_of_ne
          (cycNext_ne_self (by omega) k).symm]; exact hb0)
      · by_cases hkidx : k = idx
        · subst hkidx; exact .inr (by dsimp [b']; rw [Function.update_of_ne
            (cycNext_ne_self (by omega) idx)]; rwa [cycNext_cycNext])
        · have hnk : cycNext k ≠ idx := fun h ↦
            hki (by rw [← cycPrev_cycNext k, h, cycPrev_cycNext])
          dsimp only [b']; rw [Function.update_of_ne hkidx, Function.update_of_ne hnk]; exact hA k
    have hge := congrFun (hmin hA' (le_bool_fun_iff.mpr fun j hj ↦ by
      by_cases hjeq : j = idx <;> [subst hjeq; simpa [b', hjeq] using hj]; simp [b'] at hj)) idx
    simp only [b', Function.update_self] at hge; rw [show b idx = true from hb1] at hge; cases hge
  · refine le_antisymm (le_bool_fun_iff.mpr fun j hbj ↦ by_contra fun hnb' ↦ ?_) hle
    have hb'f : b' j = false := Bool.eq_false_iff.mpr hnb'
    have h_prev : b' (cycPrev j) = true := by
      have hp : b' (cycPrev j) = true ∨ b' (cycNext (cycPrev j)) = true := hA' (cycPrev j)
      rw [cycNext_cycPrev, hb'f] at hp; exact hp.resolve_right (by decide)
    have h_next : b' (cycNext j) = true := (hA' j).resolve_left (by simp [hb'f])
    have hle' := le_bool_fun_iff.mp hle
    refine hno (cycPrev j) ⟨hle' _ h_prev, ?_, ?_⟩
    · change b (cycNext (cycPrev j)) = true; rwa [cycNext_cycPrev]
    · rw [← cycNext_cycNext (cycPrev j), cycNext_cycPrev]; exact hle' _ h_next

/-- Forbidden-`111` characterization of `CrownBSeq m` for `4 ≤ m`. -/
theorem crownBSeq_iff {m : ℕ} (hm : 4 ≤ m) {b : Fin m → Bool} :
    CrownBSeq m b ↔ CrownASeq m b ∧
      ∀ i : Fin m, ¬ (b i = true ∧
        b ⟨(i.1 + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩ = true ∧
        b ⟨(i.1 + 2) % m, Nat.mod_lt _ (Fin.pos i)⟩ = true) :=
  crownBSeq_iff_of_three_le (by omega)

private lemma fenceBSeq_restrict {m n : ℕ} (hnm : n < m) (hn1 : 1 ≤ n) {b : Fin m → Bool}
    (hb : FenceBSeq m b) (hl : b ⟨n - 1, by omega⟩ = true) :
    FenceBSeq n (fun i : Fin n ↦ b ⟨i.1, by omega⟩) := by
  obtain ⟨hA, hno⟩ := (fenceBSeq_iff (by omega)).mp hb
  exact (fenceBSeq_iff hn1).mpr ⟨⟨fun _ ↦ ⟨(hA.1 (by omega)).1, hl⟩,
    fun i hi ↦ hA.2 i (by omega)⟩, fun i hi ↦ hno i (by omega)⟩

private lemma fenceBSeq_spliceBits_two {k : ℕ} {y : Fin (k + 2) → Bool}
    (hy : FenceBSeq (k + 2) y) :
    FenceBSeq (k + 4) (spliceBits (rfl : (k + 2) + 2 = k + 4) y ![false, true]) ∧
      spliceBits (rfl : (k + 2) + 2 = k + 4) y ![false, true] ⟨k + 2, by omega⟩ = false := by
  obtain ⟨hAy, hnoy⟩ := (fenceBSeq_iff (by omega)).mp hy
  refine ⟨(fenceBSeq_iff (by omega)).mpr ⟨spliceBits_fenceASeq (rfl : (k + 2) + 2 = k + 4)
      (show 1 ≤ k + 2 by omega) (show 1 ≤ 2 by omega) hAy
      (fun i ↦ by fin_cases i <;> [exact .inr rfl; exact .inl rfl]) rfl,
      fun i hi ⟨a0, a1, a2⟩ ↦ by
    by_cases h2 : i + 2 < k + 2
    · rw [spliceBits_lt rfl y _ (by omega)] at a0; rw [spliceBits_lt rfl y _ (by omega)] at a1
      rw [spliceBits_lt rfl y _ h2] at a2; exact hnoy i h2 ⟨a0, a1, a2⟩
    · rcases (show i = k ∨ i = k + 1 by omega) with rfl | rfl
      · rw [spliceBits_ge rfl y _ (by omega) hi] at a2; simp at a2
      · rw [spliceBits_ge rfl y _ (by omega) (by omega)] at a1; simp at a1⟩,
    by rw [spliceBits_ge rfl _ _ (by omega) (by omega)]; simp⟩

private lemma fenceBSeq_spliceBits_three {k : ℕ} {z : Fin (k + 1) → Bool}
    (hz : FenceBSeq (k + 1) z) :
    FenceBSeq (k + 4) (spliceBits (show (k + 1) + 3 = k + 4 by omega) z ![false, true, true]) ∧
      spliceBits (show (k + 1) + 3 = k + 4 by omega) z ![false, true, true]
        ⟨k + 2, by omega⟩ = true := by
  obtain ⟨hAz, hnoz⟩ := (fenceBSeq_iff (by omega)).mp hz
  refine ⟨(fenceBSeq_iff (by omega)).mpr ⟨spliceBits_fenceASeq (show (k + 1) + 3 = k + 4 by omega)
      (show 1 ≤ k + 1 by omega) (show 1 ≤ 3 by omega) hAz
      (fun i ↦ by fin_cases i <;> [exact .inr rfl; exact .inl rfl; exact .inl rfl]) rfl,
      fun i hi ⟨a0, a1, a2⟩ ↦ by
    by_cases h2 : i + 2 < k + 1
    · rw [spliceBits_lt _ z _ (by omega)] at a0; rw [spliceBits_lt _ z _ (by omega)] at a1
      rw [spliceBits_lt _ z _ h2] at a2; exact hnoz i h2 ⟨a0, a1, a2⟩
    · rcases (show i + 2 = k + 1 ∨ i = k ∨ i = k + 1 by omega) with heq | rfl | rfl
      · rw [show (⟨i + 2, hi⟩ : Fin (k + 4)) = ⟨k + 1, by omega⟩ by ext; dsimp; omega,
          spliceBits_ge _ z _ (by omega) (by omega)] at a2; simp at a2
      · rw [spliceBits_ge _ z _ (by omega) (by omega)] at a1; simp at a1
      · rw [spliceBits_ge _ z _ (by omega) (by omega)] at a0; simp at a0⟩,
    by rw [spliceBits_ge _ _ _ (by omega) (by omega),
      show (⟨k + 2 - (k + 1), by omega⟩ : Fin 3) = 1 from Fin.ext (by simp)]; rfl⟩

/-- For `1 ≤ m`, the number of `FenceBSeq m` sequences equals the Padovan number `padovanSeq m`.
-/
theorem card_fenceBSeq {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card {b : Fin m → Bool // FenceBSeq m b} = padovanSeq m := by
  match m, hm with
  | 1, _ =>
    rw [padovanSeq_one]; refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ true,
      (fenceBSeq_iff le_rfl).mpr ⟨⟨fun _ ↦ ⟨rfl, rfl⟩, by omega⟩, by omega⟩⟩, fun ⟨b, hb⟩ ↦
        Subtype.ext <| funext fun ⟨i, hi⟩ ↦ by
          rw [show (⟨i, hi⟩ : Fin 1) = ⟨0, by omega⟩ by ext; omega]
          exact (hb.fenceASeq.1 (by omega)).1⟩
  | 2, _ =>
    rw [padovanSeq_two]; refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ true,
      (fenceBSeq_iff (by omega)).mpr ⟨⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ .inl rfl⟩, by omega⟩⟩,
      fun ⟨b, hb⟩ ↦ Subtype.ext <| funext fun ⟨i, hi⟩ ↦ by
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        exacts [(hb.fenceASeq.1 (by omega)).1, (hb.fenceASeq.1 (by omega)).2]⟩
  | 3, _ =>
    rw [padovanSeq_three]; let b₀ : Fin 3 → Bool := fun i ↦ decide (i.1 ≠ 1)
    refine Fintype.card_eq_one_iff.mpr ⟨⟨b₀, (fenceBSeq_iff (by omega)).mpr
      ⟨⟨fun _ ↦ ⟨rfl, rfl⟩, fun i hi ↦ by rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
        simp [b₀]⟩, fun i hi ↦ by rcases (show i = 0 by omega) with rfl; simp [b₀]⟩⟩,
      fun ⟨b, hb⟩ ↦ Subtype.ext <| funext fun ⟨i, hi⟩ ↦ by
        obtain ⟨hA, hno⟩ := (fenceBSeq_iff (by omega)).mp hb
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
        exacts [(hA.1 (by omega)).1, Bool.eq_false_iff.mpr fun h1 ↦
          hno 0 (by omega) ⟨(hA.1 (by omega)).1, h1, (hA.1 (by omega)).2⟩, (hA.1 (by omega)).2]⟩
  | k + 4, _ =>
    have hsp := card_subtype_split (P := FenceBSeq (k + 4))
      (P₁ := fun b ↦ FenceBSeq (k + 4) b ∧ b ⟨k + 2, by omega⟩ = false)
      (P₂ := fun b ↦ FenceBSeq (k + 4) b ∧ b ⟨k + 2, by omega⟩ = true)
      (fun b ↦ by cases b ⟨k + 2, by omega⟩ <;> simp) (fun b ⟨h1, h2⟩ ↦ by simp [h1.2] at h2)
    have e1 := spliceEquiv (rfl : (k + 2) + 2 = k + 4)
      (P := fun b ↦ FenceBSeq (k + 4) b ∧ b ⟨k + 2, by omega⟩ = false) (Q := FenceBSeq (k + 2))
      ![false, true] (fun x ⟨hB, hx⟩ ↦ ⟨fun j ↦ by
        fin_cases j <;> [exact hx; exact (hB.fenceASeq.1 (by omega)).2],
        fenceBSeq_restrict (by omega) (by omega) hB
          ((hB.fenceASeq.2 (k + 1) (by omega)).resolve_right (by simp [hx]))⟩)
      fun y hy ↦ fenceBSeq_spliceBits_two hy
    have e2 := spliceEquiv (show (k + 1) + 3 = k + 4 by omega)
      (P := fun b ↦ FenceBSeq (k + 4) b ∧ b ⟨k + 2, by omega⟩ = true) (Q := FenceBSeq (k + 1))
      ![false, true, true] (fun x ⟨hB, hx⟩ ↦
        let ⟨hA, hno⟩ := (fenceBSeq_iff (by omega)).mp hB
        let hk1 : x ⟨k + 1, by omega⟩ = false := Bool.eq_false_iff.mpr fun h1 ↦
          hno (k + 1) (by omega) ⟨h1, hx, (hA.1 (by omega)).2⟩
        ⟨fun j ↦ by fin_cases j <;> [exact hk1; exact hx; exact (hA.1 (by omega)).2],
          fenceBSeq_restrict (by omega) (by omega) hB ((hA.2 k (by omega)).resolve_right
            (by simp [hk1]))⟩)
      fun z hz ↦ fenceBSeq_spliceBits_three hz
    rw [hsp, Fintype.card_congr e1, Fintype.card_congr e2, card_fenceBSeq (by omega),
      card_fenceBSeq (by omega), show k + 4 = (k + 1) + 3 by omega, padovanSeq_add_three]

private lemma crownBSeq_rotBits {m : ℕ} (hm : 3 ≤ m) {b : Fin m → Bool} :
    CrownBSeq m (rotBits b) ↔ CrownBSeq m b := by
  have h1 : ∀ i : Fin m, (⟨(i.1 + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩ : Fin m) = cycNext i :=
    fun _ ↦ rfl
  have h2 : ∀ i : Fin m, (⟨(i.1 + 2) % m, Nat.mod_lt _ (Fin.pos i)⟩ : Fin m) =
      cycNext (cycNext i) := fun i ↦ (cycNext_cycNext i).symm
  rw [crownBSeq_iff_of_three_le hm, crownBSeq_iff_of_three_le hm, crownASeq_rotBits]
  refine and_congr_right fun _ ↦ ⟨fun h i ⟨a, b1, c⟩ ↦ ?_, fun h i ⟨a, b1, c⟩ ↦ ?_⟩
  · refine h (cycPrev i) ?_
    rw [h1, h2]
    simp only [rotBits_apply, cycNext_cycPrev]
    exact ⟨a, by rwa [← h1], by rwa [← h2]⟩
  · refine h (cycNext i) ?_
    rw [h1, h2]
    rw [h1] at b1; rw [h2] at c
    simp only [rotBits_apply] at a b1 c
    exact ⟨a, b1, c⟩

private lemma crownBSeq_four_iff {b : Fin 4 → Bool} : CrownBSeq 4 b ↔ CrownTreeSeq 4 b := by
  rw [crownBSeq_iff le_rfl, crownTreeSeq_iff]
  refine ⟨fun ⟨hA, hno⟩ ↦ ?_, fun h ↦ h.elim
    (fun hev ↦ ⟨CrownTreeSeq.crownASeq (by decide) (.inl fun i ↦ congrFun hev i),
      fun i ↦ by subst hev; fin_cases i <;> decide⟩)
    (fun hodd ↦ ⟨CrownTreeSeq.crownASeq (by decide) (.inr fun i ↦ congrFun hodd i),
      fun i ↦ by subst hodd; fin_cases i <;> decide⟩)⟩
  have h0 := hA 0; have h1 := hA 1; have h2 := hA 2; have h3 := hA 3
  have n0 := hno 0; have n1 := hno 1; have n2 := hno 2; have n3 := hno 3
  rcases Bool.dichotomy (b 0) with hb0 | hb0 <;> rcases Bool.dichotomy (b 1) with hb1 | hb1 <;>
    rcases Bool.dichotomy (b 2) with hb2 | hb2 <;> rcases Bool.dichotomy (b 3) with hb3 | hb3 <;>
    first | (exfalso; simp_all; done) |
      (right; ext i; fin_cases i <;>
        simp only [Fin.reduceFinMk, hb0, hb1, hb2, hb3] <;> decide) |
      (left; ext i; fin_cases i <;>
        simp only [Fin.reduceFinMk, hb0, hb1, hb2, hb3] <;> decide)

private def insertOneOneFalse {k : ℕ} (z : Fin (k + 1) → Bool) (i : Fin (k + 5)) : Bool :=
  if _ : i.1 < 2 then true else if _ : i.1 = 2 ∨ i.1 = k + 4 then false
  else z ⟨i.1 - 3, by omega⟩
private lemma insertOneOneFalse_lt2 {k : ℕ} (z : Fin (k + 1) → Bool) {i : ℕ} (hi : i < 2) :
    insertOneOneFalse z ⟨i, by omega⟩ = true := dite_eq_left hi
private lemma insertOneOneFalse_two {k : ℕ} (z : Fin (k + 1) → Bool) :
    insertOneOneFalse z ⟨2, by omega⟩ = false := by simp [insertOneOneFalse]
private lemma insertOneOneFalse_last {k : ℕ} (z : Fin (k + 1) → Bool) :
    insertOneOneFalse z ⟨k + 4, by omega⟩ = false := by simp [insertOneOneFalse]
private lemma insertOneOneFalse_mid {k : ℕ} (z : Fin (k + 1) → Bool) {i : ℕ}
    (h1 : 3 ≤ i) (h2 : i < k + 4) :
    insertOneOneFalse z ⟨i, by omega⟩ = z ⟨i - 3, by omega⟩ := by
  simp [insertOneOneFalse, show ¬ i < 2 by omega, show ¬ (i = 2 ∨ i = k + 4) by omega]

private lemma fin_mod_of_lt {m j : ℕ} (hj : j < m) (hpos : 0 < m) :
    (⟨j % m, Nat.mod_lt _ hpos⟩ : Fin m) = ⟨j, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
private lemma fin_mod_add_zero {m j : ℕ} (hj : j = m) (hpos : 0 < m) :
    (⟨j % m, Nat.mod_lt _ hpos⟩ : Fin m) = ⟨0, hpos⟩ := by ext; dsimp; rw [hj, Nat.mod_self]

private lemma crownBSeq_of_insertOneOneFalse {k : ℕ} {z : Fin (k + 1) → Bool}
    (hz : FenceBSeq (k + 1) z) :
    CrownBSeq (k + 5) (insertOneOneFalse z) ∧
      insertOneOneFalse z ⟨0, by omega⟩ = true ∧ insertOneOneFalse z ⟨1, by omega⟩ = true := by
  obtain ⟨hAz, hnoz⟩ := (fenceBSeq_iff (by omega)).mp hz
  refine ⟨(crownBSeq_iff (by omega)).mpr ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩,
    ⟨insertOneOneFalse_lt2 z (by omega), insertOneOneFalse_lt2 z (by omega)⟩⟩
  · change insertOneOneFalse z ⟨i, hi⟩ = true ∨ insertOneOneFalse z (cycNext ⟨i, hi⟩) = true
    rcases (show i < 2 ∨ i = 2 ∨ (3 ≤ i ∧ i < k + 3) ∨ i = k + 3 ∨ i = k + 4 by omega) with
      h2 | rfl | ⟨h3, hlt⟩ | rfl | rfl
    · exact .inl (insertOneOneFalse_lt2 z h2)
    · rw [cycNext_mk_lt (m := k + 5) (i := 2) (by omega),
        insertOneOneFalse_mid z (i := 3) (by omega) (by omega)]; exact .inr (hAz.1 (by omega)).1
    · rw [cycNext_mk_lt (by omega), insertOneOneFalse_mid z h3 (by omega),
        insertOneOneFalse_mid z (by omega) (by omega)]
      simpa [show i + 1 - 3 = i - 3 + 1 by omega] using hAz.2 (i - 3) (by omega)
    · rw [insertOneOneFalse_mid z (by omega) (by omega)]; exact .inl (hAz.1 (by omega)).2
    · rw [show (⟨k + 4, hi⟩ : Fin (k + 5)) = ⟨k + 4, by omega⟩ from rfl,
        cycNext_mk_last (m := k + 5) (i := k + 4) (by omega),
        insertOneOneFalse_lt2 z Nat.zero_lt_two]; exact .inr rfl
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ (3 ≤ i ∧ i + 2 < k + 4) ∨
        i = k + 2 ∨ i = k + 3 ∨ i = k + 4 by omega) with
      rfl | rfl | rfl | ⟨h3, hlt⟩ | rfl | rfl | rfl
    · intro ⟨_, _, a⟩; rw [fin_mod_of_lt (m := k + 5) (j := 2) (by omega) (by omega),
        insertOneOneFalse_two] at a; cases a
    · intro ⟨_, a, _⟩; rw [fin_mod_of_lt (m := k + 5) (j := 2) (by omega) (by omega),
        insertOneOneFalse_two] at a; cases a
    · intro ⟨a, _⟩; rw [insertOneOneFalse_two] at a; cases a
    · intro ⟨a0, a1, a2⟩
      rw [insertOneOneFalse_mid z h3 (by omega)] at a0
      rw [fin_mod_of_lt (m := k + 5) (j := i + 1) (by omega) (by omega),
        insertOneOneFalse_mid z (by omega) (by omega)] at a1
      rw [fin_mod_of_lt (m := k + 5) (j := i + 2) (by omega) (by omega),
        insertOneOneFalse_mid z (by omega) (by omega)] at a2
      exact hnoz (i - 3) (by omega) ⟨a0,
        by rwa [show (⟨i - 3 + 1, by omega⟩ : Fin (k + 1)) = ⟨i + 1 - 3, by omega⟩ from
          Fin.ext (by dsimp; omega)],
        by rwa [show (⟨i - 3 + 2, by omega⟩ : Fin (k + 1)) = ⟨i + 2 - 3, by omega⟩ from
          Fin.ext (by dsimp; omega)]⟩
    · intro ⟨_, _, a⟩; rw [fin_mod_of_lt (m := k + 5) (j := k + 4) (by omega) (by omega),
        insertOneOneFalse_last] at a; cases a
    · intro ⟨_, a, _⟩; rw [fin_mod_of_lt (m := k + 5) (j := k + 4) (by omega) (by omega),
        insertOneOneFalse_last] at a; cases a
    · intro ⟨a, _⟩; rw [insertOneOneFalse_last] at a; cases a

/-- For `4 ≤ m`, the number of `CrownBSeq m` sequences equals the Perrin number `Nat.perrin m`. -/
theorem card_crownBSeq {m : ℕ} (hm : 4 ≤ m) :
    Fintype.card {b : Fin m → Bool // CrownBSeq m b} = Nat.perrin m := by
  rcases eq_or_lt_of_le hm with rfl | hm5
  · rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ crownBSeq_four_iff),
      card_crownTreeSeq (by omega), Nat.perrin_four]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
    have hsp1 := card_subtype_split (P := CrownBSeq (k + 5))
      (P₁ := fun b ↦ CrownBSeq (k + 5) b ∧ (b ⟨0, by omega⟩ = false ∨ b ⟨1, by omega⟩ = false))
      (P₂ := fun b ↦ CrownBSeq (k + 5) b ∧ b ⟨0, by omega⟩ = true ∧ b ⟨1, by omega⟩ = true)
      (fun b ↦ by cases b ⟨0, by omega⟩ <;> cases b ⟨1, by omega⟩ <;> simp)
      (fun b ⟨h1, h2⟩ ↦ by rcases h1.2 with h | h <;>
        [rw [h2.2.1] at h; rw [h2.2.2] at h] <;> cases h)
    have hsp2 := card_subtype_split
      (P := fun b ↦ CrownBSeq (k + 5) b ∧ (b ⟨0, by omega⟩ = false ∨ b ⟨1, by omega⟩ = false))
      (P₁ := fun b ↦ CrownBSeq (k + 5) b ∧ b ⟨0, by omega⟩ = false)
      (P₂ := fun b ↦ CrownBSeq (k + 5) b ∧ b ⟨1, by omega⟩ = false) (fun _ ↦ and_or_left)
      (fun b ⟨h1, h2⟩ ↦ by
        have hx : b ⟨0, by omega⟩ = true ∨ b (cycNext ⟨0, by omega⟩) = true :=
          h1.1.crownASeq ⟨0, by omega⟩
        rw [cycNext_mk_lt (by omega), h1.2, h2.2] at hx; simp at hx)
    let eA := crownASeqFalseZeroEquivFence (m := k + 5) (by omega)
    have e1 : {b : Fin (k + 5) → Bool // CrownBSeq (k + 5) b ∧ b ⟨0, by omega⟩ = false} ≃
        {b : Fin (k + 4) → Bool // FenceBSeq (k + 4) b} :=
      { toFun := fun x ↦ ⟨(eA ⟨x.1, x.2.1.crownASeq, x.2.2⟩).1,
          (fenceBSeq_iff (by omega)).mpr ⟨(eA ⟨x.1, x.2.1.crownASeq, x.2.2⟩).2, fun i hi ↦ by
            have hn := ((crownBSeq_iff (by omega)).mp x.2.1).2 ⟨i + 1, by omega⟩
            dsimp at hn
            simp only [eA, crownASeqFalseZeroEquivFence_apply]
            rwa [fin_mod_of_lt (m := k + 5) (by omega) (by omega),
              fin_mod_of_lt (m := k + 5) (by omega) (by omega)] at hn⟩⟩
        invFun := fun y ↦ let yA := eA.symm ⟨y.1, y.2.fenceASeq⟩; ⟨yA.1, by
          obtain ⟨-, hnoy⟩ := (fenceBSeq_iff (by omega)).mp y.2
          refine ⟨(crownBSeq_iff (by omega)).mpr ⟨yA.2.1, fun ⟨i, hi⟩ ↦ ?_⟩, yA.2.2⟩
          rcases (show i = 0 ∨ i = k + 3 ∨ i = k + 4 ∨ (1 ≤ i ∧ i < k + 3) by omega) with
            rfl | rfl | rfl | ⟨h1, hlt⟩
          · intro ⟨h0, _⟩; exact absurd h0 (by rw [yA.2.2]; decide)
          · intro ⟨_, _, h⟩; rw [fin_mod_add_zero (m := k + 5) (j := k + 5) rfl (by omega),
              yA.2.2] at h; cases h
          · intro ⟨_, h, _⟩; rw [fin_mod_add_zero (m := k + 5) (j := k + 5) rfl (by omega),
              yA.2.2] at h; cases h
          · have hv : ∀ j : ℕ, 1 ≤ j → ∀ hj : j < k + 5, yA.1 ⟨j, hj⟩ = y.1 ⟨j - 1, by omega⟩ :=
              fun j hj1 hj2 ↦ crownASeqFalseZeroEquivFence_symm_apply_succ
                (by omega) ⟨y.1, y.2.fenceASeq⟩ hj1 hj2
            dsimp; rw [fin_mod_of_lt (m := k + 5) (by omega) (by omega),
              fin_mod_of_lt (m := k + 5) (by omega) (by omega),
              hv i h1 hi, hv (i + 1) (by omega) _, hv (i + 2) (by omega) _]
            have hz := hnoy (i - 1) (by omega)
            rwa [show (⟨i - 1 + 1, by omega⟩ : Fin (k + 4)) = ⟨i + 1 - 1, by omega⟩ from
                Fin.ext (by dsimp; omega),
              show (⟨i - 1 + 2, by omega⟩ : Fin (k + 4)) = ⟨i + 2 - 1, by omega⟩ from
                Fin.ext (by dsimp; omega)] at hz⟩
        left_inv := fun x ↦ Subtype.ext <| funext fun i ↦
          congrFun (congrArg Subtype.val (eA.left_inv ⟨x.1, x.2.1.crownASeq, x.2.2⟩)) i
        right_inv := fun y ↦ Subtype.ext <| funext fun i ↦
          congrFun (congrArg Subtype.val (eA.right_inv ⟨y.1, y.2.fenceASeq⟩)) i }
    have e2 : {b : Fin (k + 5) → Bool // CrownBSeq (k + 5) b ∧ b ⟨1, by omega⟩ = false} ≃
        {b : Fin (k + 5) → Bool // CrownBSeq (k + 5) b ∧ b ⟨0, by omega⟩ = false} := by
      have h01 : cycNext (⟨0, by omega⟩ : Fin (k + 5)) = ⟨1, by omega⟩ := cycNext_mk_lt (by omega)
      exact Equiv.subtypeEquiv rotBits fun b ↦
        ⟨fun ⟨hB, h1⟩ ↦ ⟨(crownBSeq_rotBits (by omega)).mpr hB, by
          rw [rotBits_apply, h01]; exact h1⟩,
          fun ⟨hB, h0⟩ ↦ ⟨(crownBSeq_rotBits (by omega)).mp hB, by
            rw [rotBits_apply, h01] at h0; exact h0⟩⟩
    have h2l : ∀ x : {b : Fin (k + 5) → Bool //
        CrownBSeq (k + 5) b ∧ b ⟨0, by omega⟩ = true ∧ b ⟨1, by omega⟩ = true},
        x.1 ⟨2, by omega⟩ = false ∧ x.1 ⟨k + 4, by omega⟩ = false := fun x ↦ by
      obtain ⟨-, hno⟩ := (crownBSeq_iff (by omega)).mp x.2.1
      refine ⟨Bool.eq_false_iff.mpr fun h2 ↦ hno ⟨0, by omega⟩ ⟨x.2.2.1,
          by simpa [Nat.mod_eq_of_lt (show 1 < k + 5 by omega)] using x.2.2.2,
          by simpa [Nat.mod_eq_of_lt (show 2 < k + 5 by omega)] using h2⟩,
        Bool.eq_false_iff.mpr fun hl ↦ hno ⟨k + 4, by omega⟩ ⟨hl, ?_, ?_⟩⟩
      · rw [fin_mod_add_zero (m := k + 5) (j := k + 5) rfl (by omega)]; exact x.2.2.1
      · rw [show (⟨(k + 4 + 2) % (k + 5), Nat.mod_lt _ (by omega)⟩ : Fin (k + 5)) =
          ⟨1, by omega⟩ by ext; dsimp; rw [show k + 4 + 2 = 1 + (k + 5) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]; exact x.2.2.2
    have e3 : {b : Fin (k + 5) → Bool //
        CrownBSeq (k + 5) b ∧ b ⟨0, by omega⟩ = true ∧ b ⟨1, by omega⟩ = true} ≃
        {b : Fin (k + 1) → Bool // FenceBSeq (k + 1) b} :=
      { toFun := fun x ↦ ⟨fun i ↦ x.1 ⟨i.1 + 3, by omega⟩, by
          obtain ⟨hA, hno⟩ := (crownBSeq_iff (by omega)).mp x.2.1
          refine (fenceBSeq_iff (by omega)).mpr ⟨⟨fun _ ↦ ⟨?_, ?_⟩, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
          · have hx : x.1 ⟨2, by omega⟩ = true ∨ x.1 (cycNext ⟨2, by omega⟩) = true :=
              hA ⟨2, by omega⟩
            rw [cycNext_mk_lt (by omega), (h2l x).1] at hx; exact hx.resolve_left (by decide)
          · have hx : x.1 ⟨k + 3, by omega⟩ = true ∨ x.1 (cycNext ⟨k + 3, by omega⟩) = true :=
              hA ⟨k + 3, by omega⟩
            rw [cycNext_mk_lt (by omega), (h2l x).2] at hx; exact hx.resolve_right (by decide)
          · have hx : x.1 ⟨i + 3, by omega⟩ = true ∨ x.1 (cycNext ⟨i + 3, by omega⟩) = true :=
              hA ⟨i + 3, by omega⟩
            rwa [cycNext_mk_lt (by omega)] at hx
          · simpa [Nat.mod_eq_of_lt (show i + 3 + 1 < k + 5 by omega),
              Nat.mod_eq_of_lt (show i + 3 + 2 < k + 5 by omega)] using hno ⟨i + 3, by omega⟩⟩
        invFun := fun z ↦ ⟨insertOneOneFalse z.1, crownBSeq_of_insertOneOneFalse z.2⟩
        left_inv := fun x ↦ Subtype.ext <| funext fun ⟨i, hi⟩ ↦ by
          dsimp; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = k + 4 ∨ (3 ≤ i ∧ i < k + 4) by omega)
            with rfl | rfl | rfl | rfl | ⟨h3, hlt⟩
          exacts [(insertOneOneFalse_lt2 _ (by omega)).trans x.2.2.1.symm,
            (insertOneOneFalse_lt2 _ (by omega)).trans x.2.2.2.symm,
            (insertOneOneFalse_two _).trans (h2l x).1.symm,
            (insertOneOneFalse_last _).trans (h2l x).2.symm,
            (insertOneOneFalse_mid _ h3 hlt).trans (congrArg x.1 (Fin.ext (by dsimp; omega)))]
        right_inv := fun z ↦ Subtype.ext <| funext fun ⟨i, hi⟩ ↦ by
          dsimp; rw [insertOneOneFalse_mid z.1 (by omega) (by omega)]
          exact congrArg z.1 (Fin.ext (by dsimp; omega)) }
    rw [hsp1, hsp2, Fintype.card_congr e2, Fintype.card_congr e1, Fintype.card_congr e3,
      card_fenceBSeq (by omega), card_fenceBSeq (by omega)]
    have hP := perrin_eq_two_mul_padovanSeq_add (m := k + 5) (by omega)
    rw [show k + 5 - 1 = k + 4 by omega, show k + 5 - 4 = k + 1 by omega] at hP; rw [hP]; omega


end Papers.arxiv_2505_11947
