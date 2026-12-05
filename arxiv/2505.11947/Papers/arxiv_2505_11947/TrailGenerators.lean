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


public import Papers.arxiv_2505_11947.TrailCounting

/-!
# Bit-List Generators for Maximal Zig-Zag Trails

Constructive duplicate-free bit-list generators with linear-delay step counters for all six
trail-level admissibility families (`FenceASeq`, `CrownASeq`, `FenceBSeq`, `CrownBSeq`,
`FenceCSeq`, `CrownCSeq`), matching the Fibonacci, Lucas, Padovan, and Perrin recurrences.

## Main declarations

- `listToBitSeq`, `enum_complete_of_nodup_card`
- `genFenceAWithSteps`, `genCrownAWithSteps`, `genFenceBWithSteps`, `genCrownBWithSteps`,
  `genFenceCWithSteps`, `genCrownCWithSteps`
- `genFenceA_spec`, `genCrownA_spec`, `genFenceB_spec`, `genCrownB_spec`,
  `genFenceC_spec`, `genCrownC_spec`

## Source correspondence

- `takatora-counting.tex`:
  - Section 4.1–4.3 (linear-delay listing of `𝒜_N`, `ℬ_N`, and `𝒞_N`)
-/

public section

namespace Papers.arxiv_2505_11947

open Finset Function

section TrailBitGenerators

/-- Convert a Boolean list `l` of length `m` into a bit sequence `Fin m → Bool`. -/
def listToBitSeq {m : ℕ} (l : List Bool) (hl : l.length = m) : Fin m → Bool :=
  fun i ↦ l[i.1]'(hl.symm ▸ i.2)

lemma listToBitSeq_def {m : ℕ} (l : List Bool) (hl : l.length = m) (i : Fin m) :
    listToBitSeq l hl i = l[i.1]'(hl.symm ▸ i.2) := by
  unfold listToBitSeq; rfl

theorem listToBitSeq_injective {m : ℕ} {l₁ l₂ : List Bool} (h₁ : l₁.length = m)
    (h₂ : l₂.length = m) (heq : listToBitSeq l₁ h₁ = listToBitSeq l₂ h₂) : l₁ = l₂ :=
  List.ext_getElem (h₁.trans h₂.symm) fun i hi₁ _ ↦
    congrFun heq ⟨i, h₁ ▸ hi₁⟩

theorem enum_complete_of_nodup_card {m : ℕ} {P : (Fin m → Bool) → Prop}
    [Fintype {b : Fin m → Bool // P b}]
    {L : List (List Bool)} (hnd : L.Nodup) (hlen : ∀ l ∈ L, l.length = m)
    (hsound : ∀ l (hl : l ∈ L), P (listToBitSeq l (hlen l hl)))
    (hcard : L.length = Fintype.card {b : Fin m → Bool // P b}) :
    ∀ b : Fin m → Bool, P b ↔ ∃ l ∈ L, ∃ hl : l.length = m, listToBitSeq l hl = b := by
  classical
  let f : {l : List Bool // l ∈ L} → {b : Fin m → Bool // P b} :=
    fun x ↦ ⟨listToBitSeq x.1 (hlen x.1 x.2), hsound x.1 x.2⟩
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (listToBitSeq_injective (hlen x.1 x.2) (hlen y.1 y.2) (congrArg Subtype.val hxy))
  have hcard_dom : Fintype.card {l : List Bool // l ∈ L} = L.length := by
    rw [Fintype.card_of_subtype L.toFinset (fun _ ↦ List.mem_toFinset)]
    exact List.toFinset_card_of_nodup hnd
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_dom.trans hcard⟩
  intro b; constructor
  · intro hb
    obtain ⟨⟨l, hl⟩, hfl⟩ := hf_bij.2 ⟨b, hb⟩
    exact ⟨l, hl, hlen l hl, congrArg Subtype.val hfl⟩
  · rintro ⟨l, hl, hlen_l, rfl⟩
    exact hsound l hl

/-- Recursive generator with step counter for all `FenceASeq m` bit-lists (`|out| = Nat.fib m`). -/
def genFenceAWithSteps : ℕ → List (List Bool) × ℕ
  | 0 => ([], 1)
  | 1 => ([[true]], 1)
  | 2 => ([[true, true]], 2)
  | n + 3 =>
    let (a, sa) := genFenceAWithSteps (n + 2)
    let (b, sb) := genFenceAWithSteps (n + 1)
    (a.map (true :: ·) ++ b.map (fun l ↦ true :: false :: l), sa + sb + a.length + b.length)

theorem genFenceA_spec : ∀ m : ℕ,
    let (L, s) := genFenceAWithSteps m
    L.Nodup ∧ L.length = Nat.fib m ∧ (∀ l ∈ L, l.length = m) ∧
    (∀ l ∈ L, ∀ hl : l.length = m, FenceASeq m (listToBitSeq l hl)) ∧
    (1 ≤ m → s ≤ 3 * L.length * m)
  | 0 => by simp [genFenceAWithSteps]
  | 1 => by
    refine ⟨by simp, by simp, by simp, ?_, by simp⟩
    intro l hl hl1; simp only [List.mem_singleton] at hl; subst hl
    rw [fenceASeq_def]; exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun i hi ↦ by omega⟩
  | 2 => by
    refine ⟨by simp, by simp, by simp, ?_, by simp⟩
    intro l hl hl2; simp only [List.mem_singleton] at hl; subst hl
    rw [fenceASeq_def]
    refine ⟨fun _ ↦ ⟨rfl, rfl⟩, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0; left; rfl
  | n + 3 => by
    have ih2 := genFenceA_spec (n + 2)
    have ih1 := genFenceA_spec (n + 1)
    set a := (genFenceAWithSteps (n + 2)).1
    set sa := (genFenceAWithSteps (n + 2)).2
    set b := (genFenceAWithSteps (n + 1)).1
    set sb := (genFenceAWithSteps (n + 1)).2
    obtain ⟨ha_nd, ha_len, ha_l, ha_f, ha_s⟩ := ih2
    obtain ⟨hb_nd, hb_len, hb_l, hb_f, hb_s⟩ := ih1
    have hnd : (a.map (true :: ·) ++ b.map (fun l ↦ true :: false :: l)).Nodup := by
      rw [List.nodup_append]
      refine ⟨ha_nd.map (fun _ _ h ↦ (List.cons.inj h).2),
        hb_nd.map (fun _ _ h ↦ (List.cons.inj (List.cons.inj h).2).2), ?_⟩
      intro x hx y hy hxy; subst hxy
      obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp hx
      obtain ⟨l₂, hl₂, h2⟩ := List.mem_map.mp hy
      have hlen1 : l₁.length = n + 2 := ha_l l₁ hl₁
      have h10 : l₁[0]'(by omega) = true :=
        ((fenceASeq_def (n + 2) _).mp (ha_f l₁ hl₁ hlen1)).1 (by omega) |>.1
      have hcons := (List.cons.inj h2).2
      rcases l₁ with _ | ⟨c, cs⟩
      · simp at hlen1
      · simp only [List.cons.injEq] at hcons
        change c = true at h10
        rw [← hcons.1] at h10
        cases h10
    have hlen_all : ∀ l ∈ a.map (true :: ·) ++ b.map (fun l ↦ true :: false :: l),
        l.length = n + 3 := by
      intro l hl; rcases List.mem_append.mp hl with h | h
      · obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp h; simp [ha_l l₁ hl₁]
      · obtain ⟨l₂, hl₂, rfl⟩ := List.mem_map.mp h; simp [hb_l l₂ hl₂]
    refine ⟨hnd, ?_, hlen_all, fun l hl hlm ↦ ?_, fun _ ↦ ?_⟩
    · simp only [List.length_append, List.length_map]
      rw [ha_len, hb_len, show n + 3 = (n + 1) + 2 by omega, Nat.fib_add_two (n := n + 1),
        show n + 1 + 1 = n + 2 by omega]; omega
    · rw [fenceASeq_def]
      rcases List.mem_append.mp hl with h | h
      · obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp h
        have hlen1 := ha_l l₁ hl₁
        obtain ⟨h1e, h1c⟩ := (fenceASeq_def (n + 2) _).mp (ha_f l₁ hl₁ hlen1)
        refine ⟨fun _ ↦ ⟨rfl, ?_⟩, fun i hi ↦ ?_⟩
        · simpa [listToBitSeq, show n + 3 - 1 = (n + 2 - 1) + 1 by omega] using (h1e (by omega)).2
        · cases i with
          | zero => left; rfl
          | succ j => exact h1c j (by omega)
      · obtain ⟨l₂, hl₂, rfl⟩ := List.mem_map.mp h
        have hlen2 := hb_l l₂ hl₂
        obtain ⟨h2e, h2c⟩ := (fenceASeq_def (n + 1) _).mp (hb_f l₂ hl₂ hlen2)
        refine ⟨fun _ ↦ ⟨rfl, ?_⟩, fun i hi ↦ ?_⟩
        · simpa [listToBitSeq, show n + 3 - 1 = (n + 1 - 1) + 2 by omega] using (h2e (by omega)).2
        · cases i with
          | zero => left; rfl
          | succ j =>
            cases j with
            | zero => right; exact (h2e (by omega)).1
            | succ k => exact h2c k (by omega)
    · have hsa := ha_s (by omega); have hsb := hb_s (by omega)
      simp only [List.length_append, List.length_map]
      change sa + sb + a.length + b.length ≤ 3 * (a.length + b.length) * (n + 3)
      nlinarith

/-- Generator with step counter for all `CrownASeq m` bit-lists (`|out| = Nat.lucas m`, `m ≥ 4`). -/
def genCrownAWithSteps (m : ℕ) : List (List Bool) × ℕ :=
  let (a1, s1) := genFenceAWithSteps (m - 1)
  let (a0, s0) := genFenceAWithSteps m
  (a1.map (false :: ·) ++ a1.map (· ++ [false]) ++ a0,
    s1 + s0 + a1.length * m + a1.length * m)

private lemma lucas_eq_two_mul_fib_add (m : ℕ) (hm : 2 ≤ m) :
    Nat.lucas m = 2 * Nat.fib (m - 1) + Nat.fib m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · rw [Nat.lucas_two, Nat.fib_one, Nat.fib_two]
    · have hL3 : Nat.lucas 3 = Nat.lucas 1 + Nat.lucas 2 := Nat.lucas_add_two 1
      rw [Nat.lucas_one, Nat.lucas_two] at hL3
      have hF3 : Nat.fib 3 = Nat.fib 1 + Nat.fib 2 := Nat.fib_add_two
      rw [Nat.fib_one, Nat.fib_two] at hF3
      rw [show (1 + 2 : ℕ) = 3 by rfl, hL3, show (3 - 1 : ℕ) = 2 by rfl, Nat.fib_two, hF3]
    · have hL : Nat.lucas (k + 4) = Nat.lucas (k + 2) + Nat.lucas (k + 3) :=
        Nat.lucas_add_two (k + 2)
      have hF1 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
      have hF2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have ih1 := ih k (by omega)
      have ih2 := ih (k + 1) (by omega)
      simp only [show k + 2 - 1 = k + 1 by omega, show k + 1 + 2 - 1 = k + 2 by omega,
        show k + 2 + 2 - 1 = k + 3 by omega, show k + 1 + 2 = k + 3 by omega,
        show k + 2 + 2 = k + 4 by omega] at ih1 ih2 hL hF1 hF2 ⊢
      omega

theorem genCrownA_spec {m : ℕ} (hm : 4 ≤ m) :
    let (L, s) := genCrownAWithSteps m
    L.Nodup ∧ L.length = Nat.lucas m ∧ (∀ l ∈ L, l.length = m) ∧
    (∀ l ∈ L, ∀ hl : l.length = m, CrownASeq m (listToBitSeq l hl)) ∧
    s ≤ 4 * L.length * m := by
  obtain ⟨h1_nd, h1_len, h1_l, h1_f, h1_s⟩ := genFenceA_spec (m - 1)
  obtain ⟨h0_nd, h0_len, h0_l, h0_f, h0_s⟩ := genFenceA_spec m
  set a1 := (genFenceAWithSteps (m - 1)).1
  set s1 := (genFenceAWithSteps (m - 1)).2
  set a0 := (genFenceAWithSteps m).1
  set s0 := (genFenceAWithSteps m).2
  have hhead_a1 : ∀ l (hl : l ∈ a1), l[0]'(by rw [h1_l l hl]; omega) = true := fun l hl ↦
    ((fenceASeq_def (m - 1) _).mp (h1_f l hl (h1_l l hl))).1 (by omega) |>.1
  have hhead_a0 : ∀ l (hl : l ∈ a0), l[0]'(by rw [h0_l l hl]; omega) = true := fun l hl ↦
    ((fenceASeq_def m _).mp (h0_f l hl (h0_l l hl))).1 (by omega) |>.1
  have hlast_a0 : ∀ l (hl : l ∈ a0), l[m - 1]'(by rw [h0_l l hl]; omega) = true := fun l hl ↦
    ((fenceASeq_def m _).mp (h0_f l hl (h0_l l hl))).1 (by omega) |>.2
  have hnd : (a1.map (false :: ·) ++ a1.map (· ++ [false]) ++ a0).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨h1_nd.map (fun _ _ h ↦ (List.cons.inj h).2),
      h1_nd.map (fun _ _ h ↦ List.append_inj_left' h rfl), ?_⟩, h0_nd, ?_⟩
    · intro x hx y hy hxy; subst hxy
      obtain ⟨l₁, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨l₂, hl₂, h2⟩ := List.mem_map.mp hy
      have h0 := hhead_a1 l₂ hl₂
      have hlen2 := h1_l l₂ hl₂
      rcases l₂ with _ | ⟨c, cs⟩
      · simp at hlen2; omega
      · simp only [List.cons_append, List.cons.injEq] at h2
        change c = true at h0
        rw [h2.1] at h0; cases h0
    · intro x hx y hy hxy; subst hxy
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨l₁, _, rfl⟩ := List.mem_map.mp h
        have h0 := hhead_a0 (false :: l₁) hy; simp at h0
      · obtain ⟨l₂, hl₂, rfl⟩ := List.mem_map.mp h
        have hl := hlast_a0 (l₂ ++ [false]) hy
        have hlen2 := h1_l l₂ hl₂
        have h2l : (l₂ ++ [false])[m - 1]'(by rw [List.length_append, hlen2]; simp) =
            false := by
          rw [List.getElem_append_right (by rw [hlen2])]
          simp [hlen2]
        simp [h2l] at hl
  have hlen_all : ∀ l ∈ a1.map (false :: ·) ++ a1.map (· ++ [false]) ++ a0, l.length = m := by
    intro l hl; rcases List.mem_append.mp hl with h12 | h0
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp h1; have := h1_l l₁ hl₁; simp; omega
      · obtain ⟨l₂, hl₂, rfl⟩ := List.mem_map.mp h2; have := h1_l l₂ hl₂; simp; omega
    · exact h0_l l h0
  refine ⟨hnd, ?_, hlen_all, fun l hl hlm ↦ ?_, ?_⟩
  · simp only [List.length_append, List.length_map]
    rw [h1_len, h0_len, lucas_eq_two_mul_fib_add m (by omega)]; omega
  · rw [crownASeq_def]; intro i
    rcases List.mem_append.mp hl with h12 | h0
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp h1
        have hlen1 := h1_l l₁ hl₁
        obtain ⟨he, hc⟩ := (fenceASeq_def (m - 1) _).mp (h1_f l₁ hl₁ hlen1)
        by_cases hi0 : i.1 = 0
        · right
          dsimp only [listToBitSeq]
          simp only [hi0, zero_add, Nat.mod_eq_of_lt (by omega : 1 < m)]
          exact (he (by omega)).1
        · by_cases hil : i.1 + 1 = m
          · left
            simpa [listToBitSeq, show i.1 = (m - 1 - 1) + 1 by omega] using (he (by omega)).2
          · dsimp only [listToBitSeq]
            simp only [Nat.mod_eq_of_lt (by omega : i.1 + 1 < m)]
            obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi0
            simpa [listToBitSeq, hj] using hc j (by omega)
      · obtain ⟨l₂, hl₂, rfl⟩ := List.mem_map.mp h2
        have hlen2 := h1_l l₂ hl₂
        obtain ⟨he, hc⟩ := (fenceASeq_def (m - 1) _).mp (h1_f l₂ hl₂ hlen2)
        by_cases hil : i.1 + 1 = m
        · right
          dsimp only [listToBitSeq]
          simp only [hil, Nat.mod_self]
          rw [List.getElem_append_left (by rw [hlen2]; omega)]
          exact (he (by omega)).1
        · by_cases hi2 : i.1 + 2 = m
          · left
            dsimp only [listToBitSeq]
            rw [List.getElem_append_left (by rw [hlen2]; omega)]
            simpa [listToBitSeq, show i.1 = m - 1 - 1 by omega] using (he (by omega)).2
          · have hstep := hc i.1 (by omega)
            dsimp only [listToBitSeq] at hstep ⊢
            simp only [Nat.mod_eq_of_lt (by omega : i.1 + 1 < m)]
            rw [List.getElem_append_left (by rw [hlen2]; omega),
              List.getElem_append_left (by rw [hlen2]; omega)]
            exact hstep
    · obtain ⟨he, hc⟩ := (fenceASeq_def m _).mp (h0_f l h0 hlm)
      by_cases hil : i.1 + 1 = m
      · left; simpa [listToBitSeq, show i.1 = m - 1 by omega] using (he (by omega)).2
      · simp only [listToBitSeq, Nat.mod_eq_of_lt (by omega : i.1 + 1 < m)]
        exact hc i.1 (by omega)
  · have hs1 := h1_s (by omega); have hs0 := h0_s (by omega)
    simp only [List.length_append, List.length_map]
    change s1 + s0 + a1.length * m + a1.length * m ≤ 4 * (a1.length + a1.length + a0.length) * m
    have h1m : a1.length * (m - 1) ≤ a1.length * m := Nat.mul_le_mul_left _ (by omega)
    nlinarith

/-- Recursive generator with step counter for all `FenceBSeq m` bit-lists
(`|out| = padovanSeq m`). -/
def genFenceBWithSteps : ℕ → List (List Bool) × ℕ
  | 0 => ([], 1)
  | 1 => ([[true]], 1)
  | 2 => ([[true, true]], 2)
  | 3 => ([[true, false, true]], 3)
  | n + 4 =>
    let (a, sa) := genFenceBWithSteps (n + 2)
    let (b, sb) := genFenceBWithSteps (n + 1)
    (a.map (fun l ↦ true :: false :: l) ++ b.map (fun l ↦ true :: true :: false :: l),
      sa + sb + a.length + b.length)

theorem genFenceB_spec : ∀ m : ℕ,
    let (L, s) := genFenceBWithSteps m
    L.Nodup ∧ L.length = padovanSeq m ∧ (∀ l ∈ L, l.length = m) ∧
    (∀ l ∈ L, ∀ hl : l.length = m, FenceBSeq m (listToBitSeq l hl)) ∧
    (1 ≤ m → s ≤ 3 * L.length * m)
  | 0 => by simp [genFenceBWithSteps, padovanSeq_zero]
  | 1 => by
    refine ⟨by simp, by simp [padovanSeq_one], by simp, ?_, by simp⟩
    intro l hl hl1; simp only [List.mem_singleton] at hl; subst hl
    rw [fenceBSeq_iff (by omega), fenceASeq_def]
    exact ⟨⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ hi ↦ by omega⟩, fun _ hi ↦ by omega⟩
  | 2 => by
    refine ⟨by simp, by simp [padovanSeq_two], by simp, ?_, by simp⟩
    intro l hl hl2; simp only [List.mem_singleton] at hl; subst hl
    rw [fenceBSeq_iff (by omega), fenceASeq_def]
    refine ⟨⟨fun _ ↦ ⟨rfl, rfl⟩, fun i hi ↦ ?_⟩, fun _ hi ↦ by omega⟩
    have hi0 : i = 0 := by omega
    subst hi0; left; rfl
  | 3 => by
    refine ⟨by simp, by simp [padovanSeq_three], by simp, ?_, by simp⟩
    intro l hl hl3; simp only [List.mem_singleton] at hl; subst hl
    rw [fenceBSeq_iff (by omega), fenceASeq_def]
    refine ⟨⟨fun _ ↦ ⟨rfl, rfl⟩, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
    · have hi01 : i = 0 ∨ i = 1 := by omega
      rcases hi01 with rfl | rfl <;> simp [listToBitSeq]
    · have hi0 : i = 0 := by omega
      subst hi0; rintro ⟨-, h1, -⟩; simp [listToBitSeq] at h1
  | n + 4 => by
    have ih2 := genFenceB_spec (n + 2)
    have ih1 := genFenceB_spec (n + 1)
    set a := (genFenceBWithSteps (n + 2)).1
    set sa := (genFenceBWithSteps (n + 2)).2
    set b := (genFenceBWithSteps (n + 1)).1
    set sb := (genFenceBWithSteps (n + 1)).2
    obtain ⟨ha_nd, ha_len, ha_l, ha_f, ha_s⟩ := ih2
    obtain ⟨hb_nd, hb_len, hb_l, hb_f, hb_s⟩ := ih1
    have hnd : (a.map (fun l ↦ true :: false :: l) ++
        b.map (fun l ↦ true :: true :: false :: l)).Nodup := by
      rw [List.nodup_append]
      refine ⟨ha_nd.map (fun _ _ h ↦ (List.cons.inj (List.cons.inj h).2).2),
        hb_nd.map (fun _ _ h ↦ (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).2), ?_⟩
      intro x hx y hy hxy; subst hxy
      obtain ⟨l₁, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨l₂, _, h2⟩ := List.mem_map.mp hy
      simp at h2
    have hlen_all : ∀ l ∈ a.map (fun l ↦ true :: false :: l) ++
        b.map (fun l ↦ true :: true :: false :: l), l.length = n + 4 := by
      intro l hl; rcases List.mem_append.mp hl with h | h
      · obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp h; simp [ha_l l₁ hl₁]
      · obtain ⟨l₂, hl₂, rfl⟩ := List.mem_map.mp h; simp [hb_l l₂ hl₂]
    refine ⟨hnd, by simp [ha_len, hb_len, padovanSeq_add_three],
      hlen_all, fun l hl hlm ↦ ?_, fun _ ↦ ?_⟩
    · rw [fenceBSeq_iff (by omega), fenceASeq_def]
      rcases List.mem_append.mp hl with h | h
      · obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp h
        have hlen1 := ha_l l₁ hl₁
        obtain ⟨h1a, h1t⟩ := (fenceBSeq_iff (by omega)).mp (ha_f l₁ hl₁ hlen1)
        obtain ⟨h1e, h1c⟩ := (fenceASeq_def (n + 2) _).mp h1a
        refine ⟨⟨fun _ ↦ ⟨rfl, ?_⟩, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
        · simpa [listToBitSeq, show n + 4 - 1 = (n + 2 - 1) + 2 by omega] using (h1e (by omega)).2
        · cases i with
          | zero => left; rfl
          | succ j =>
            cases j with
            | zero => right; exact (h1e (by omega)).1
            | succ k => exact h1c k (by omega)
        · cases i with
          | zero => rintro ⟨-, h1, -⟩; simp [listToBitSeq] at h1
          | succ j =>
            cases j with
            | zero => rintro ⟨h0, -, -⟩; simp [listToBitSeq] at h0
            | succ k => exact h1t k (by omega)
      · obtain ⟨l₂, hl₂, rfl⟩ := List.mem_map.mp h
        have hlen2 := hb_l l₂ hl₂
        obtain ⟨h2a, h2t⟩ := (fenceBSeq_iff (by omega)).mp (hb_f l₂ hl₂ hlen2)
        obtain ⟨h2e, h2c⟩ := (fenceASeq_def (n + 1) _).mp h2a
        refine ⟨⟨fun _ ↦ ⟨rfl, ?_⟩, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
        · simpa [listToBitSeq, show n + 4 - 1 = (n + 1 - 1) + 3 by omega] using (h2e (by omega)).2
        · cases i with
          | zero => left; rfl
          | succ j =>
            cases j with
            | zero => left; rfl
            | succ k =>
              cases k with
              | zero => right; exact (h2e (by omega)).1
              | succ r => exact h2c r (by omega)
        · cases i with
          | zero => rintro ⟨-, -, h2⟩; simp [listToBitSeq] at h2
          | succ j =>
            cases j with
            | zero => rintro ⟨-, h1, -⟩; simp [listToBitSeq] at h1
            | succ k =>
              cases k with
              | zero => rintro ⟨h0, -, -⟩; simp [listToBitSeq] at h0
              | succ r => exact h2t r (by omega)
    · have hsa := ha_s (by omega); have hsb := hb_s (by omega)
      simp only [List.length_append, List.length_map]
      change sa + sb + a.length + b.length ≤ 3 * (a.length + b.length) * (n + 4)
      nlinarith

/-- Generator with step counter for all `CrownBSeq m` bit-lists
(`|out| = Nat.perrin m`, `m ≥ 4`). -/
def genCrownBWithSteps (m : ℕ) : List (List Bool) × ℕ :=
  let (b1, s1) := genFenceBWithSteps (m - 1)
  let (b4, s4) := genFenceBWithSteps (m - 4)
  (b1.map (false :: ·) ++ b1.map (· ++ [false]) ++
    b4.map (fun l ↦ true :: false :: (l ++ [false, true])),
    s1 + s4 + (b1.length + b1.length + b4.length) * m)

theorem genCrownB_spec {m : ℕ} (hm : 4 ≤ m) :
    let (L, s) := genCrownBWithSteps m
    L.Nodup ∧ L.length = Nat.perrin m ∧ (∀ l ∈ L, l.length = m) ∧
    (∀ l ∈ L, ∀ hl : l.length = m, CrownBSeq m (listToBitSeq l hl)) ∧
    s ≤ 4 * L.length * m := by
  obtain ⟨h1_nd, h1_len, h1_l, h1_f, h1_s⟩ := genFenceB_spec (m - 1)
  obtain ⟨h4_nd, h4_len, h4_l, h4_f, h4_s⟩ := genFenceB_spec (m - 4)
  set b1 := (genFenceBWithSteps (m - 1)).1
  set s1 := (genFenceBWithSteps (m - 1)).2
  set b4 := (genFenceBWithSteps (m - 4)).1
  set s4 := (genFenceBWithSteps (m - 4)).2
  have hhead_b1 : ∀ l (hl : l ∈ b1), l[0]'(by rw [h1_l l hl]; omega) = true := fun l hl ↦
    ((fenceASeq_def (m - 1) _).mp (h1_f l hl (h1_l l hl)).fenceASeq).1 (by omega) |>.1
  have hnd : (b1.map (false :: ·) ++ b1.map (· ++ [false]) ++
      b4.map (fun l ↦ true :: false :: (l ++ [false, true]))).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨h1_nd.map (fun _ _ h ↦ (List.cons.inj h).2),
      h1_nd.map (fun _ _ h ↦ List.append_inj_left' h rfl), ?_⟩,
      h4_nd.map (fun _ _ h ↦
        List.append_inj_left' (List.cons.inj (List.cons.inj h).2).2 rfl), ?_⟩
    · intro x hx y hy hxy; subst hxy
      obtain ⟨l₁, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨l₂, hl₂, h2⟩ := List.mem_map.mp hy
      have h0 := hhead_b1 l₂ hl₂
      have hlen2 := h1_l l₂ hl₂
      rcases l₂ with _ | ⟨c, cs⟩
      · simp at hlen2; omega
      · simp only [List.cons_append, List.cons.injEq] at h2
        change c = true at h0
        rw [h2.1] at h0; cases h0
    · intro x hx y hy hxy; subst hxy
      obtain ⟨l₃, hl₃, h3⟩ := List.mem_map.mp hy
      rcases List.mem_append.mp hx with h1 | h2
      · obtain ⟨l₁, _, rfl⟩ := List.mem_map.mp h1; simp at h3
      · obtain ⟨l₂, hl₂, rfl⟩ := List.mem_map.mp h2
        have hlast_eq := congrArg (fun l ↦ l.reverse.head?) h3
        simp at hlast_eq
  have hlen_all : ∀ l ∈ b1.map (false :: ·) ++ b1.map (· ++ [false]) ++
      b4.map (fun l ↦ true :: false :: (l ++ [false, true])), l.length = m := by
    intro l hl; rcases List.mem_append.mp hl with h12 | h4
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp h1; have := h1_l l₁ hl₁; simp; omega
      · obtain ⟨l₂, hl₂, rfl⟩ := List.mem_map.mp h2; have := h1_l l₂ hl₂; simp; omega
    · obtain ⟨l₃, hl₃, rfl⟩ := List.mem_map.mp h4; have := h4_l l₃ hl₃; simp; omega
  have hcard_eq : (b1.map (false :: ·) ++ b1.map (· ++ [false]) ++
      b4.map (fun l ↦ true :: false :: (l ++ [false, true]))).length = Nat.perrin m := by
    simp only [List.length_append, List.length_map, h1_len, h4_len]
    rcases Nat.eq_or_lt_of_le hm with rfl | hm5
    · simp [padovanSeq_three, padovanSeq_zero]
    · rw [perrin_eq_two_mul_padovanSeq_add hm5]; omega
  refine ⟨hnd, hcard_eq, hlen_all, fun l hl hlm ↦ ?_, ?_⟩
  · rw [crownBSeq_iff hm, crownASeq_def]
    rcases List.mem_append.mp hl with h12 | h4
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp h1
        have hlen1 := h1_l l₁ hl₁
        obtain ⟨h1a, h1t⟩ := (fenceBSeq_iff (by omega)).mp (h1_f l₁ hl₁ hlen1)
        obtain ⟨he, hc⟩ := (fenceASeq_def (m - 1) _).mp h1a
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
        · by_cases hi0 : i.1 = 0
          · right
            dsimp only [listToBitSeq]
            simp only [hi0, zero_add, Nat.mod_eq_of_lt (by omega : 1 < m)]
            exact (he (by omega)).1
          · by_cases hil : i.1 + 1 = m
            · left
              simpa [listToBitSeq, show i.1 = (m - 1 - 1) + 1 by omega] using (he (by omega)).2
            · dsimp only [listToBitSeq]
              simp only [Nat.mod_eq_of_lt (by omega : i.1 + 1 < m)]
              obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi0
              simpa [listToBitSeq, hj] using hc j (by omega)
        · by_cases hi0 : i.1 = 0
          · rintro ⟨h0, -, -⟩; simp [listToBitSeq, hi0] at h0
          · by_cases hil : i.1 + 1 = m
            · rintro ⟨-, h1, -⟩
              simp [listToBitSeq, hil] at h1
            · by_cases hi2 : i.1 + 2 = m
              · rintro ⟨-, -, h2⟩
                simp [listToBitSeq, show (i.1 + 2) % m = 0 by rw [hi2, Nat.mod_self]] at h2
              · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi0
                have ht := h1t j (by omega)
                simp only [listToBitSeq, hj,
                  Nat.mod_eq_of_lt (by omega : j + 1 + 1 < m),
                  Nat.mod_eq_of_lt (by omega : j + 1 + 2 < m),
                  List.getElem_cons_succ] at ht ⊢
                exact ht
      · obtain ⟨l₂, hl₂, rfl⟩ := List.mem_map.mp h2
        have hlen2 := h1_l l₂ hl₂
        obtain ⟨h2a, h2t⟩ := (fenceBSeq_iff (by omega)).mp (h1_f l₂ hl₂ hlen2)
        obtain ⟨he, hc⟩ := (fenceASeq_def (m - 1) _).mp h2a
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
        · by_cases hil : i.1 + 1 = m
          · right
            dsimp only [listToBitSeq]
            simp only [hil, Nat.mod_self]
            rw [List.getElem_append_left (by rw [hlen2]; omega)]
            exact (he (by omega)).1
          · by_cases hi2 : i.1 + 2 = m
            · left; dsimp only [listToBitSeq]
              rw [List.getElem_append_left (by rw [hlen2]; omega)]
              simpa [listToBitSeq, show i.1 = m - 1 - 1 by omega] using (he (by omega)).2
            · have hstep := hc i.1 (by omega)
              dsimp only [listToBitSeq] at hstep ⊢
              simp only [Nat.mod_eq_of_lt (by omega : i.1 + 1 < m)]
              rw [List.getElem_append_left (by rw [hlen2]; omega),
                List.getElem_append_left (by rw [hlen2]; omega)]
              exact hstep
        · by_cases hil : i.1 + 1 = m
          · rintro ⟨h0, -, -⟩
            dsimp only [listToBitSeq] at h0
            rw [List.getElem_append_right (by rw [hlen2]; omega)] at h0
            simp [hlen2, show i.1 - (m - 1) = 0 by omega] at h0
          · by_cases hi2 : i.1 + 2 = m
            · rintro ⟨-, h1, -⟩
              dsimp only [listToBitSeq] at h1
              simp only [Nat.mod_eq_of_lt (by omega : i.1 + 1 < m)] at h1
              rw [List.getElem_append_right (by rw [hlen2]; omega)] at h1
              simp [hlen2, show i.1 + 1 - (m - 1) = 0 by omega] at h1
            · by_cases hi3 : i.1 + 3 = m
              · rintro ⟨-, -, h2⟩
                dsimp only [listToBitSeq] at h2
                simp only [Nat.mod_eq_of_lt (by omega : i.1 + 2 < m)] at h2
                rw [List.getElem_append_right (by rw [hlen2]; omega)] at h2
                simp [hlen2, show i.1 + 2 - (m - 1) = 0 by omega] at h2
              · have hm1 : (i.1 + 1) % m = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
                have hm2 : (i.1 + 2) % m = i.1 + 2 := Nat.mod_eq_of_lt (by omega)
                have ht := h2t i.1 (by omega)
                dsimp only [listToBitSeq] at ht ⊢
                simp only [hm1, hm2]
                rw [List.getElem_append_left (by rw [hlen2]; omega),
                  List.getElem_append_left (by rw [hlen2]; omega),
                  List.getElem_append_left (by rw [hlen2]; omega)]
                exact ht
    · obtain ⟨l₃, hl₃, rfl⟩ := List.mem_map.mp h4
      have hlen3 := h4_l l₃ hl₃
      have hm5 : 5 ≤ m := by
        by_contra hlt; have hm4 : m = 4 := by omega
        subst hm4; simp [genFenceBWithSteps] at hl₃
      obtain ⟨h3a, h3t⟩ := (fenceBSeq_iff (by omega)).mp (h4_f l₃ hl₃ hlen3)
      obtain ⟨he, hc⟩ := (fenceASeq_def (m - 4) _).mp h3a
      have hget : ∀ k (hk : k < m),
          (true :: false :: (l₃ ++ [false, true]))[k]'(by simp [hlen3]; omega) =
            if k = 0 ∨ k = m - 1 then true
            else if k = 1 ∨ k = m - 2 then false
            else l₃[k - 2]?.getD false := fun k hk ↦ by
        rcases k with _ | _ | k'
        · simp
        · simp [show 1 ≠ m - 1 by omega]
        · simp only [List.getElem_cons_succ]
          by_cases hk1 : k' + 2 = m - 1
          · have hge : l₃.length ≤ k' := by rw [hlen3]; omega
            rw [List.getElem_append_right hge]
            simp [hk1, hlen3, show k' - (m - 4) = 1 by omega]
          · by_cases hk2 : k' + 2 = m - 2
            · have hge : l₃.length ≤ k' := by rw [hlen3]; omega
              rw [List.getElem_append_right hge]
              simp [hk2, hlen3, show k' - (m - 4) = 0 by omega,
                show m - 2 ≠ 0 by omega, show m - 2 ≠ m - 1 by omega]
            · have hklt : k' < l₃.length := by rw [hlen3]; omega
              rw [List.getElem_append_left hklt]
              simp [hk1, hk2, List.getElem?_eq_getElem hklt]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have hi_lt : i.1 < m := i.2
        have hnxt_lt : (i.1 + 1) % m < m := Nat.mod_lt _ i.pos
        dsimp only [listToBitSeq]
        rw [hget i.1 hi_lt, hget ((i.1 + 1) % m) hnxt_lt]
        by_cases hi0 : i.1 = 0
        · left; simp [hi0]
        · by_cases hi1 : i.1 = 1
          · right
            rw [hi1, one_add_one_eq_two, Nat.mod_eq_of_lt (by omega : 2 < m)]
            simp only [show ¬ (2 = 0 ∨ 2 = m - 1) by omega,
              show ¬ (2 = 1 ∨ 2 = m - 2) by omega, ↓reduceIte,
              List.getElem?_eq_getElem (by rw [hlen3]; omega : 2 - 2 < l₃.length), Option.getD_some]
            exact (he (by omega)).1
          · by_cases hil : i.1 = m - 1
            · left; simp [hil]
            · by_cases hil2 : i.1 = m - 2
              · right
                rw [hil2, show m - 2 + 1 = m - 1 by omega,
                  Nat.mod_eq_of_lt (by omega : m - 1 < m)]
                simp
              · by_cases hil3 : i.1 = m - 3
                · left
                  simp only [show ¬ (i.1 = 0 ∨ i.1 = m - 1) by omega,
                    show ¬ (i.1 = 1 ∨ i.1 = m - 2) by omega, ↓reduceIte,
                    List.getElem?_eq_getElem (by rw [hlen3]; omega : i.1 - 2 < l₃.length),
                    Option.getD_some]
                  simpa [listToBitSeq, show i.1 - 2 = m - 4 - 1 by omega] using (he (by omega)).2
                · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < m)]
                  simp only [show ¬ (i.1 = 0 ∨ i.1 = m - 1) by omega,
                    show ¬ (i.1 = 1 ∨ i.1 = m - 2) by omega,
                    show ¬ (i.1 + 1 = 0 ∨ i.1 + 1 = m - 1) by omega,
                    show ¬ (i.1 + 1 = 1 ∨ i.1 + 1 = m - 2) by omega, ↓reduceIte,
                    List.getElem?_eq_getElem (by rw [hlen3]; omega : i.1 - 2 < l₃.length),
                    List.getElem?_eq_getElem (by rw [hlen3]; omega : i.1 + 1 - 2 < l₃.length),
                    Option.getD_some]
                  simpa [listToBitSeq, show i.1 - 2 + 1 = i.1 + 1 - 2 by omega] using
                    hc (i.1 - 2) (by omega)
      · dsimp only [listToBitSeq]
        rw [hget i.1 i.2, hget ((i.1 + 1) % m) (Nat.mod_lt _ i.pos),
          hget ((i.1 + 2) % m) (Nat.mod_lt _ i.pos)]
        by_cases hi0 : i.1 = 0
        · rintro ⟨-, h1, -⟩
          rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : 1 < m)] at h1
          simp [show 1 ≠ m - 1 by omega] at h1
        · by_cases hi1 : i.1 = 1
          · rintro ⟨h0, -, -⟩; simp [hi1, show 1 ≠ m - 1 by omega] at h0
          · by_cases hil : i.1 = m - 1
            · rintro ⟨-, -, h2⟩
              rw [hil, show m - 1 + 2 = 1 + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : 1 < m)] at h2
              simp [show 1 ≠ m - 1 by omega] at h2
            · by_cases hil2 : i.1 = m - 2
              · rintro ⟨h0, -, -⟩
                simp [hil2, show m - 2 ≠ 0 by omega, show m - 2 ≠ m - 1 by omega] at h0
              · by_cases hil3 : i.1 = m - 3
                · rintro ⟨-, h1, -⟩
                  rw [hil3, show m - 3 + 1 = m - 2 by omega,
                    Nat.mod_eq_of_lt (by omega : m - 2 < m)] at h1
                  simp [show m - 2 ≠ 0 by omega, show m - 2 ≠ m - 1 by omega] at h1
                · by_cases hil4 : i.1 = m - 4
                  · rintro ⟨-, -, h2⟩
                    rw [hil4, show m - 4 + 2 = m - 2 by omega,
                      Nat.mod_eq_of_lt (by omega : m - 2 < m)] at h2
                    simp [show m - 2 ≠ 0 by omega, show m - 2 ≠ m - 1 by omega] at h2
                  · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < m),
                      Nat.mod_eq_of_lt (by omega : i.1 + 2 < m)]
                    simp only [show ¬ (i.1 = 0 ∨ i.1 = m - 1) by omega,
                      show ¬ (i.1 = 1 ∨ i.1 = m - 2) by omega,
                      show ¬ (i.1 + 1 = 0 ∨ i.1 + 1 = m - 1) by omega,
                      show ¬ (i.1 + 1 = 1 ∨ i.1 + 1 = m - 2) by omega,
                      show ¬ (i.1 + 2 = 0 ∨ i.1 + 2 = m - 1) by omega,
                      show ¬ (i.1 + 2 = 1 ∨ i.1 + 2 = m - 2) by omega, ↓reduceIte,
                      List.getElem?_eq_getElem (by rw [hlen3]; omega : i.1 - 2 < l₃.length),
                      List.getElem?_eq_getElem (by rw [hlen3]; omega : i.1 + 1 - 2 < l₃.length),
                      List.getElem?_eq_getElem (by rw [hlen3]; omega : i.1 + 2 - 2 < l₃.length),
                      Option.getD_some]
                    simpa [listToBitSeq, show i.1 - 2 + 1 = i.1 + 1 - 2 by omega,
                      show i.1 - 2 + 2 = i.1 + 2 - 2 by omega] using h3t (i.1 - 2) (by omega)
  · have hs1 := h1_s (by omega)
    simp only [List.length_append, List.length_map]
    change s1 + s4 + (b1.length + b1.length + b4.length) * m ≤
      4 * (b1.length + b1.length + b4.length) * m
    have h1m : b1.length * (m - 1) ≤ b1.length * m := Nat.mul_le_mul_left _ (by omega)
    rcases Nat.eq_or_lt_of_le hm with rfl | hm5
    · have hs4_eq : s4 = 1 := rfl
      have hb1_pos : 1 ≤ b1.length := by rw [h1_len, padovanSeq_three]
      nlinarith
    · have hs4 := h4_s (by omega)
      have h4m : b4.length * (m - 4) ≤ b4.length * m := Nat.mul_le_mul_left _ (by omega)
      nlinarith

/-- Generator with step counter for all `FenceCSeq m` bit-lists (`1 ≤ m`). -/
def genFenceCWithSteps (m : ℕ) : List (List Bool) × ℕ :=
  if m % 2 = 1 then
    ([List.ofFn (fun i : Fin m ↦ decide (i.1 % 2 = 0))], m)
  else
    let out := (List.finRange (m / 2)).map (fun p ↦ List.ofFn (mFenceSeqOfIndex p))
    (out, out.length * m)

/-- Unapplied definitional equality for `genFenceCWithSteps`. -/
lemma genFenceCWithSteps_def (m : ℕ) :
    genFenceCWithSteps m =
      if m % 2 = 1 then
        ([List.ofFn (fun i : Fin m ↦ decide (i.1 % 2 = 0))], m)
      else
        let out := (List.finRange (m / 2)).map (fun p ↦ List.ofFn (mFenceSeqOfIndex p))
        (out, out.length * m) := by rfl

theorem genFenceC_spec {m : ℕ} (hm : 1 ≤ m) :
    let (L, s) := genFenceCWithSteps m
    L.Nodup ∧ (∀ l ∈ L, l.length = m) ∧
    (∀ l ∈ L, ∀ hl : l.length = m, FenceCSeq m (listToBitSeq l hl)) ∧
    L.length = Fintype.card {b : Fin m → Bool // FenceCSeq m b} ∧
    s ≤ 4 * L.length * m := by
  dsimp only [genFenceCWithSteps]
  split_ifs with hodd
  · have hmo : Odd m := Nat.odd_iff.mpr hodd
    refine ⟨by simp, by simp, fun l hl hlm ↦ ?_, ?_, by simp; omega⟩
    · simp only [List.mem_singleton] at hl; subst hl
      rw [fenceCSeq_iff_of_odd hmo, nFenceTreeSeq_def]
      intro i; simp [listToBitSeq, Nat.even_iff]
    · simp [card_fenceCSeq_of_odd hmo]
  · have hme : Even m := Nat.even_iff.mpr (by omega)
    have hm2 : 2 ≤ m := by obtain ⟨r, rfl⟩ := hme; omega
    have hinj : Function.Injective
        (fun p : Fin (m / 2) ↦ List.ofFn (mFenceSeqOfIndex (m := m) p)) := by
      intro p₁ p₂ hp
      have hfn : mFenceSeqOfIndex (m := m) p₁ = mFenceSeqOfIndex (m := m) p₂ :=
        List.ofFn_injective hp
      by_contra hne
      have hlt_or : p₁.1 < p₂.1 ∨ p₂.1 < p₁.1 := Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h))
      rcases hlt_or with hlt | hlt
      · have hv := congrFun hfn ⟨2 * p₁.1 + 1, by omega⟩
        simp [mFenceSeqOfIndex_apply, show 2 * p₁.1 + 1 ≠ m - 1 by omega,
          show (2 * p₁.1) / 2 = p₁.1 by omega, not_le.mpr hlt] at hv
      · have hv := congrFun hfn ⟨2 * p₂.1 + 1, by omega⟩
        simp [mFenceSeqOfIndex_apply, show 2 * p₂.1 + 1 ≠ m - 1 by omega,
          show (2 * p₂.1) / 2 = p₂.1 by omega, not_le.mpr hlt] at hv
    refine ⟨(List.nodup_finRange _).map hinj, ?_, fun l hl hlm ↦ ?_, ?_, ?_⟩
    · intro l hl; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hl; simp
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hl
      rw [fenceCSeq_iff_of_even hme hm2]
      have heq : listToBitSeq (List.ofFn (mFenceSeqOfIndex (m := m) p)) hlm =
          mFenceSeqOfIndex p := by funext i; simp [listToBitSeq]
      rw [heq]; exact mFenceTreeSeq_ofIndex hme hm2 p
    · rw [List.length_map, List.length_finRange, card_fenceCSeq_of_even hme hm2]
    · simp only [List.length_map, List.length_finRange]
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)

/-- Generator with step counter for all `CrownCSeq m` bit-lists (`Even m`, `4 ≤ m`). -/
def genCrownCWithSteps (m : ℕ) : List (List Bool) × ℕ :=
  ([List.ofFn (fun i : Fin m ↦ decide (Even i.1)),
    List.ofFn (fun i : Fin m ↦ decide (Odd i.1))], 2 * m)

/-- Unapplied definitional equality for `genCrownCWithSteps`. -/
lemma genCrownCWithSteps_def (m : ℕ) :
    genCrownCWithSteps m =
      ([List.ofFn (fun i : Fin m ↦ decide (Even i.1)),
        List.ofFn (fun i : Fin m ↦ decide (Odd i.1))], 2 * m) := by rfl

theorem genCrownC_spec {m : ℕ} (hme : Even m) (hm4 : 4 ≤ m) :
    let (L, s) := genCrownCWithSteps m
    L.Nodup ∧ (∀ l ∈ L, l.length = m) ∧
    (∀ l ∈ L, ∀ hl : l.length = m, CrownCSeq m (listToBitSeq l hl)) ∧
    L.length = Fintype.card {b : Fin m → Bool // CrownCSeq m b} ∧
    s ≤ 4 * L.length * m := by
  dsimp only [genCrownCWithSteps]
  have hne : List.ofFn (fun i : Fin m ↦ decide (Even i.1)) ≠
      List.ofFn (fun i : Fin m ↦ decide (Odd i.1)) := fun h ↦ by
    have h0 := congrFun (List.ofFn_injective h) ⟨0, by omega⟩
    simp at h0
  refine ⟨by simp [hne], ?_, fun l hl hlm ↦ ?_, ?_, by simp; omega⟩
  · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp
  · rw [crownCSeq_iff_of_even hme hm4, crownTreeSeq_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · left; funext i; simp [listToBitSeq]
    · right; funext i; simp [listToBitSeq]
  · simp [card_crownCSeq_of_even hme hm4]

end TrailBitGenerators

end Papers.arxiv_2505_11947
