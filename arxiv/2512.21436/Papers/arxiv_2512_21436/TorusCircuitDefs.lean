module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Giridhar, Philipp Vojta, Zohar
   Nussinov, Gerardo Ortiz, Andriy H. Nevidomskyy, "Algebraic Fusion in a (2+1)-dimensional
   Lattice Model with Generalized Symmetries", arXiv:2512.21436 (v1),
   https://arxiv.org/abs/2512.21436. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21436.Defs
public import Papers.arxiv_2512_21436.TorusGateCalculus

/-!
# Torus L-Shell Decomposition and Duality Circuit Definitions

Defines the L-shaped layer partition (`torusL0`, `torusLayer`, `torusU`) on `TorusSite Lx Ly`,
the boundary neighborhood sets (`startCzPhysNb`, `startCzAncNb`, `flipCzPhysNb`), and every
stage of the sequential torus duality circuit (`uSPrimeTorus`, `uFlipTorus`, `uStartTorus`,
`uMoveTorus`, `uMoveSeq`, `uFinalTorus`, `uBulkTorus`, `uFinish1Torus`, `uFinish2Torus`,
`uFinishTorus`, `uTorus`, `uTorusEM`), along with set-level movement images (`moveOutX`,
`moveOutZ`).
-/

public section

open QuantumInformation

namespace Papers.arxiv_2512_21436

section LShellDecomposition

lemma zmod_natCast_injOn_Icc {n a b : ℕ} (ha : 2 ≤ a) (hb : b ≤ n) :
    Set.InjOn (fun k : ℕ ↦ (k : ZMod n)) (Set.Icc (a - 1) b) := by
  intro k₁ hk₁ k₂ hk₂ heq; simp only [Set.mem_Icc] at hk₁ hk₂
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub k₁ k₂ n).mp (by simpa using heq)
  have hbnd : -(n : ℤ) < (k₂ : ℤ) - (k₁ : ℤ) ∧ (k₂ : ℤ) - (k₁ : ℤ) < (n : ℤ) := by omega
  have ht0 : t = 0 := by nlinarith
  rw [ht0, mul_zero] at ht; omega

lemma zmod_natCast_ne_zero {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ((k : ℕ) : ZMod n) ≠ 0 := fun h ↦ by
  have hv := congr_arg ZMod.val h; rw [ZMod.val_natCast_of_lt hkn, ZMod.val_zero] at hv; omega

private lemma zmod_one_ne_zero {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  simpa using zmod_natCast_ne_zero (n := n) (k := 1) le_rfl (by omega)

lemma zmod_val_mem_Ico {n : ℕ} [NeZero n] {a : ZMod n} (ha : a ≠ 0) : 1 ≤ a.val ∧ a.val < n :=
  ⟨Nat.pos_of_ne_zero fun hv ↦ ha (by simpa [hv] using (ZMod.natCast_zmod_val a).symm),
    ZMod.val_lt _⟩

lemma zmod_val_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) {a : ZMod n} (ha : a + 1 ≠ 0) :
    (a + 1).val = a.val + 1 := by
  rw [ZMod.val_add, ZMod.val_one'' (by omega)]
  have hlt := ZMod.val_lt a
  have hne : a.val + 1 ≠ n := fun he ↦ ha (by
    rw [← ZMod.natCast_zmod_val a, ← Nat.cast_one, ← Nat.cast_add, he, ZMod.natCast_self])
  exact Nat.mod_eq_of_lt (by omega)

lemma zmod_add_one_zero_or_val_ge {n m : ℕ} [NeZero n] (hn : 2 ≤ n) {x : ZMod n}
    (hx : m ≤ x.val) : x + 1 = 0 ∨ m ≤ (x + 1).val := by
  by_cases h0 : x + 1 = 0
  · exact Or.inl h0
  · exact Or.inr (by rw [zmod_val_add_one hn h0]; omega)

/-- Boundary L-shell `L₀ = {q | q.1 = 0 ∨ q.2 = 0}` on the $L_x \times L_y$ torus. -/
def torusL0 {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] : Finset (TorusSite Lx Ly) :=
  Finset.univ.filter (fun q : TorusSite Lx Ly ↦ q.1 = 0 ∨ q.2 = 0)

@[simp] lemma mem_torusL0 {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (q : TorusSite Lx Ly) :
    q ∈ (torusL0 : Finset (TorusSite Lx Ly)) ↔ q.1 = 0 ∨ q.2 = 0 := by simp [torusL0]

/-- Finset of all boundary ancilla sites `BoundarySite Lx Ly`. -/
def torusBoundarySites {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] : Finset (BoundarySite Lx Ly) :=
  Finset.univ

@[simp] lemma mem_torusBoundarySites {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (s : BoundarySite Lx Ly) : s ∈ (torusBoundarySites : Finset (BoundarySite Lx Ly)) :=
  Finset.mem_univ s

/-- L-shaped layer `L_k` on the $L_x \times L_y$ torus (`1 ≤ k < Lx`). -/
def torusLayer {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (k : ℕ) : Finset (TorusSite Lx Ly) :=
  if k < Ly then (Finset.univ.filter (fun q : TorusSite Lx Ly ↦
      k ≤ q.1.val ∧ k ≤ q.2.val ∧ (q.1.val = k ∨ q.2.val = k))) ∪
      {(0, (k : ZMod Ly)), ((k : ZMod Lx), 0)}
  else insert (0, 0) (Finset.univ.filter (fun q : TorusSite Lx Ly ↦ k ≤ q.1.val ∧ q.2 = 0))

lemma torusLayer_lt {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {k : ℕ} (hk : k < Ly) :
    (torusLayer (Lx := Lx) (Ly := Ly) k) =
      (Finset.univ.filter (fun q : TorusSite Lx Ly ↦
        k ≤ q.1.val ∧ k ≤ q.2.val ∧ (q.1.val = k ∨ q.2.val = k))) ∪
        {(0, (k : ZMod Ly)), ((k : ZMod Lx), 0)} := by simp [torusLayer, hk]

lemma torusLayer_ge {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {k : ℕ} (hk : Ly ≤ k) :
    (torusLayer (Lx := Lx) (Ly := Ly) k) =
      insert (0, 0) (Finset.univ.filter (fun q : TorusSite Lx Ly ↦ k ≤ q.1.val ∧ q.2 = 0)) := by
  simp [torusLayer, Nat.not_lt.mpr hk]

lemma mem_torusLayer_sdiff_torusL0 {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    {k : ℕ} (hk1 : 1 ≤ k) (hkLy : k < Ly) (q : TorusSite Lx Ly) :
    q ∈ (torusLayer (Lx := Lx) (Ly := Ly) k) \ torusL0 ↔ min q.1.val q.2.val = k := by
  rw [Finset.mem_sdiff, torusLayer_lt hkLy, Finset.mem_union, Finset.mem_filter, mem_torusL0]
  simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun _ ↦ ⟨Or.inl ⟨by omega, by omega, by omega⟩, ?_⟩⟩
  · rintro ⟨h | (rfl | rfl), hnot⟩ <;> [omega; simp at hnot; simp at hnot]
  · rw [← ZMod.val_eq_zero q.1, ← ZMod.val_eq_zero q.2]; omega

lemma torusLayer_sdiff_torusL0_eq_empty {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {k : ℕ}
    (hk : Ly ≤ k) : (torusLayer (Lx := Lx) (Ly := Ly) k) \ torusL0 = ∅ := by
  ext q; simp only [Finset.mem_sdiff, torusLayer_ge hk, Finset.mem_insert, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_torusL0, Finset.notMem_empty, iff_false, not_and, not_not]
  rintro (rfl | ⟨_, hq2⟩); exacts [Or.inl rfl, Or.inr hq2]

lemma disjoint_torusL0_torusLayer_sdiff {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (k : ℕ) :
    Disjoint (torusL0 : Finset (TorusSite Lx Ly)) (torusLayer k \ torusL0) :=
  disjoint_sdiff_self_right

lemma pairwiseDisjoint_torusLayer_sdiff {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] :
    (Set.Ico 1 Ly).Pairwise (fun k₁ k₂ ↦
      Disjoint (torusLayer (Lx := Lx) (Ly := Ly) k₁ \ torusL0) (torusLayer k₂ \ torusL0)) := by
  intro k₁ hk₁ k₂ hk₂ hne; rw [Finset.disjoint_left]; intro q h₁ h₂
  rw [mem_torusLayer_sdiff_torusL0 hk₁.1 hk₁.2] at h₁
  rw [mem_torusLayer_sdiff_torusL0 hk₂.1 hk₂.2] at h₂; exact hne (h₁.symm.trans h₂)

lemma torusL0_union_biUnion_torusLayer {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (_hLxLy : Ly ≤ Lx) :
    (torusL0 : Finset (TorusSite Lx Ly)) ∪
      (Finset.Ico 1 Ly).biUnion (fun k ↦ torusLayer k \ torusL0) = Finset.univ := by
  ext q; simp only [Finset.mem_union, mem_torusL0, Finset.mem_biUnion, Finset.mem_Ico,
    Finset.mem_univ, iff_true]
  by_cases h0 : q.1 = 0 ∨ q.2 = 0
  · exact Or.inl h0
  · rw [← ZMod.val_eq_zero q.1, ← ZMod.val_eq_zero q.2] at h0
    have hlt : min q.1.val q.2.val < Ly := lt_of_le_of_lt (min_le_right _ _) (ZMod.val_lt q.2)
    exact Or.inr ⟨min q.1.val q.2.val, ⟨by omega, hlt⟩,
      (mem_torusLayer_sdiff_torusL0 (by omega) hlt q).mpr rfl⟩

/-- Union of the first `k` L-shells `L₁ ∪ ... ∪ L_k`. -/
def torusU {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (k : ℕ) : Finset (TorusSite Lx Ly) :=
  (Finset.Icc 1 k).biUnion torusLayer

lemma torusU_zero {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] :
    (torusU (Lx := Lx) (Ly := Ly) 0) = ∅ := by simp [torusU]

lemma torusU_succ {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (k : ℕ) :
    (torusU (Lx := Lx) (Ly := Ly) (k + 1)) = torusU k ∪ torusLayer (k + 1) := by
  rw [torusU, torusU, show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.biUnion_insert, Finset.union_comm]

lemma mem_torusU_iff {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {k : ℕ} (_hLxLy : Ly ≤ Lx)
    (hk : k < Ly) (q : TorusSite Lx Ly) :
    q ∈ (torusU (Lx := Lx) (Ly := Ly) k) ↔
      (q.1 = 0 ∧ 1 ≤ q.2.val ∧ q.2.val ≤ k) ∨
      (q.2 = 0 ∧ 1 ≤ q.1.val ∧ q.1.val ≤ k) ∨
      (q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ min q.1.val q.2.val ≤ k) := by
  simp only [torusU, Finset.mem_biUnion, Finset.mem_Icc]; constructor
  · rintro ⟨j, ⟨hj1, hjk⟩, hqj⟩
    rw [torusLayer_lt (by omega : j < Ly), Finset.mem_union, Finset.mem_filter,
      Finset.mem_insert, Finset.mem_singleton] at hqj
    rcases hqj with ⟨_, h1, h2, h3⟩ | rfl | rfl
    · right; right; rw [← ZMod.val_ne_zero (a := q.1), ← ZMod.val_ne_zero (a := q.2)]
      refine ⟨by omega, by omega, by omega⟩
    · left; refine ⟨rfl, ?_, ?_⟩ <;> rw [ZMod.val_natCast_of_lt (by omega)] <;> omega
    · right; left; refine ⟨rfl, ?_, ?_⟩ <;> rw [ZMod.val_natCast_of_lt (by omega)] <;> omega
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · refine ⟨q.2.val, ⟨h2, h3⟩, ?_⟩; rw [torusLayer_lt (by omega)]
      have hq' : q = (0, (q.2.val : ZMod Ly)) := Prod.ext h1 (ZMod.natCast_zmod_val q.2).symm
      exact Finset.mem_union_right _ (hq' ▸ Finset.mem_insert_self _ _)
    · refine ⟨q.1.val, ⟨h2, h3⟩, ?_⟩; rw [torusLayer_lt (by omega)]
      have hq' : q = (((q.1.val : ℕ) : ZMod Lx), 0) :=
        Prod.ext (ZMod.natCast_zmod_val q.1).symm h1
      exact Finset.mem_union_right _
        (hq' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl))
    · rw [← ZMod.val_ne_zero] at h1 h2
      refine ⟨min q.1.val q.2.val, ⟨by omega, h3⟩, ?_⟩
      rw [torusLayer_lt (by omega), Finset.mem_union, Finset.mem_filter]
      exact Or.inl ⟨Finset.mem_univ _, by omega, by omega,
        (min_choice _ _).imp Eq.symm Eq.symm⟩

lemma disjoint_torusU_torusLayer {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {m : ℕ} (hLxLy : Ly ≤ Lx)
    (hm : m < Ly - 1) :
    Disjoint (torusU (Lx := Lx) (Ly := Ly) m) (torusLayer (m + 1)) := by
  rw [Finset.disjoint_left]; intro q hqU hqL
  rw [mem_torusU_iff hLxLy (by omega) q] at hqU
  rw [torusLayer_lt (by omega : m + 1 < Ly), Finset.mem_union, Finset.mem_filter,
    Finset.mem_insert, Finset.mem_singleton] at hqL
  rcases hqL with ⟨_, h1, h2, h3⟩ | rfl | rfl
  · rcases hqU with ⟨hq1, _⟩ | ⟨hq2, _⟩ | ⟨_, _, hmin⟩ <;>
      [rw [hq1, ZMod.val_zero] at h1; rw [hq2, ZMod.val_zero] at h2; skip] <;> omega
  · rw [ZMod.val_natCast_of_lt (by omega : m + 1 < Ly)] at hqU
    rcases hqU with ⟨_, _, hle⟩ | ⟨hq2, _, _⟩ | ⟨hq1, _⟩
    · omega
    · exact zmod_natCast_ne_zero (by omega) (by omega) hq2
    · exact hq1 rfl
  · rw [ZMod.val_natCast_of_lt (by omega : m + 1 < Lx)] at hqU
    rcases hqU with ⟨hq1, _, _⟩ | ⟨_, _, hle⟩ | ⟨_, hq2, _⟩
    · exact zmod_natCast_ne_zero (by omega) (by omega) hq1
    · omega
    · exact hq2 rfl

lemma torusU_compl_eq_torusLayer {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (_hLy : 2 ≤ Ly)
    (hLxLy : Ly ≤ Lx) :
    Finset.univ \ (torusU (Lx := Lx) (Ly := Ly) (Ly - 1)) = torusLayer Ly := by
  ext q; have hlt : Ly - 1 < Ly := by omega
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and,
    mem_torusU_iff (k := Ly - 1) hLxLy hlt, torusLayer_ge (le_refl Ly), Finset.mem_insert,
    Finset.mem_filter]
  push Not; constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hq1 : q.1 = 0
    · by_cases hq2 : q.2 = 0
      · exact Or.inl (Prod.ext hq1 hq2)
      · have := zmod_val_mem_Ico hq2; have := h1 hq1 this.1; omega
    · by_cases hq2 : q.2 = 0
      · have := zmod_val_mem_Ico hq1; have := h2 hq2 this.1; exact Or.inr ⟨by omega, hq2⟩
      · have := h3 hq1 hq2; have := ZMod.val_lt q.2; omega
  · rintro (rfl | ⟨hge, hq2⟩)
    · exact ⟨fun _ h ↦ absurd h (by simp), fun _ h ↦ absurd h (by simp),
        fun h _ ↦ absurd rfl h⟩
    · exact ⟨fun h1 _ ↦ absurd (ZMod.val_eq_zero q.1 |>.mpr h1 ▸ hge) (by omega),
        fun _ _ ↦ by omega, fun _ h2 ↦ absurd hq2 h2⟩

lemma moveLayerH_mem_torusLayer {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {m k : ℕ}
    (hm : m < Ly - 1) (hk1 : m + 1 ≤ k) (hk2 : k ≤ Lx) :
    (((k : ℕ) : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly)) ∈
      (torusLayer (Lx := Lx) (Ly := Ly) (m + 1)) := by
  rw [torusLayer_lt (by omega : m + 1 < Ly), Finset.mem_union, Finset.mem_filter,
    Finset.mem_insert, Finset.mem_singleton]
  rcases Nat.eq_or_lt_of_le hk2 with rfl | hlt
  · right; left; simp
  · left; refine ⟨Finset.mem_univ _, ?_, ?_, Or.inr ?_⟩
    · rw [ZMod.val_natCast_of_lt hlt]; exact hk1
    · rw [ZMod.val_natCast_of_lt (by omega)]
    · exact ZMod.val_natCast_of_lt (by omega)

lemma moveLayerV_mem_torusLayer {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {m k : ℕ} (hLxLy : Ly ≤ Lx)
    (hm : m < Ly - 1) (hk1 : m + 1 ≤ k) (hk2 : k ≤ Ly) :
    (((m + 1 : ℕ) : ZMod Lx), ((k : ℕ) : ZMod Ly)) ∈
      (torusLayer (Lx := Lx) (Ly := Ly) (m + 1)) := by
  rw [torusLayer_lt (by omega : m + 1 < Ly), Finset.mem_union, Finset.mem_filter,
    Finset.mem_insert, Finset.mem_singleton]
  rcases Nat.eq_or_lt_of_le hk2 with rfl | hlt
  · right; right; simp
  · left; refine ⟨Finset.mem_univ _, ?_, ?_, Or.inl ?_⟩
    · rw [ZMod.val_natCast_of_lt (by omega)]
    · rw [ZMod.val_natCast_of_lt hlt]; exact hk1
    · exact ZMod.val_natCast_of_lt (by omega)

lemma notMem_torusU_x0 {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {m : ℕ} (k : ℕ) (hLxLy : Ly ≤ Lx)
    (hm : m < Ly) (hk1 : m + 1 ≤ k) (hk2 : k ≤ Lx) :
    (((k : ℕ) : ZMod Lx), (0 : ZMod Ly)) ∉ (torusU (Lx := Lx) (Ly := Ly) m) := by
  rw [mem_torusU_iff hLxLy hm]
  rintro (⟨_, h2, _⟩ | ⟨_, h2, h3⟩ | ⟨_, h2, _⟩)
  · rw [ZMod.val_zero] at h2; omega
  · have hkx : k < Lx := Nat.lt_of_le_of_ne hk2 fun he ↦ by
      subst he; rw [ZMod.natCast_self, ZMod.val_zero] at h2; omega
    rw [ZMod.val_natCast_of_lt hkx] at h3; omega
  · exact h2 rfl

lemma notMem_torusU_0y {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {m : ℕ} (k : ℕ) (hLxLy : Ly ≤ Lx)
    (hm : m < Ly) (hk1 : m + 1 ≤ k) (hk2 : k ≤ Ly) :
    ((0 : ZMod Lx), ((k : ℕ) : ZMod Ly)) ∉ (torusU (Lx := Lx) (Ly := Ly) m) := by
  rw [mem_torusU_iff hLxLy hm]
  rintro (⟨_, h2, h3⟩ | ⟨_, h2, _⟩ | ⟨h1, _⟩)
  · have hky : k < Ly := Nat.lt_of_le_of_ne hk2 fun he ↦ by
      subst he; rw [ZMod.natCast_self, ZMod.val_zero] at h2; omega
    rw [ZMod.val_natCast_of_lt hky] at h3; omega
  · rw [ZMod.val_zero] at h2; omega
  · exact h1 rfl

end LShellDecomposition

section TorusUnitaryCircuit

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

/-- Extended-space qubit index type `Fin (Lx * Ly + (Lx + Ly - 1))`. -/
abbrev ExtQubit (Lx Ly : ℕ) := Fin (Lx * Ly + (Lx + Ly - 1))

/-- Four nearest-neighbor plaquette offsets `{(0,0), (1,0), (0,1), (1,1)}`. -/
def torusPlaqOffsets : Finset (TorusSite Lx Ly) := {(0, 0), (1, 0), (0, 1), (1, 1)}

/-- Controlled-$Z$ edges for $\mathcal{U}'_s$. -/
noncomputable def torusSPrimeCzEdges : Finset (ExtQubit Lx Ly × ExtQubit Lx Ly) :=
  (torusBoundarySites.product torusPlaqOffsets).image
    (fun p ↦ (ancIdx p.1, physIdx (p.1.1 + p.2)))

/-- Partial-gauging unitary $\mathcal{U}'_s$ (`NEW-PRL.tex` after L2259). -/
noncomputable def uSPrimeTorus : unitary (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) :=
  czProd torusSPrimeCzEdges * hadamardProd (torusBoundarySites.image ancIdx)

/-- Controlled-$Z$ edges for $\mathcal{U}_{\mathrm{flip}}$ (`eqn:U_flip_torus`, L2577). -/
noncomputable def torusFlipCzEdges : Finset (ExtQubit Lx Ly × ExtQubit Lx Ly) :=
  insert (ancIdx ⟨(0, 0), Or.inl rfl⟩, physIdx (0, 0))
    (((Finset.Ico 1 Lx).biUnion (fun k ↦
        {(ancIdx ⟨((k : ZMod Lx), 0), Or.inr rfl⟩, physIdx ((k : ZMod Lx), 0)),
         (ancIdx ⟨((k : ZMod Lx), 0), Or.inr rfl⟩, physIdx (((k + 1 : ℕ) : ZMod Lx), 0))})) ∪
     ((Finset.Ico 1 Ly).biUnion (fun k ↦
        {(ancIdx ⟨(0, (k : ZMod Ly)), Or.inl rfl⟩, physIdx (0, (k : ZMod Ly))),
         (ancIdx ⟨(0, (k : ZMod Ly)), Or.inl rfl⟩, physIdx (0, ((k + 1 : ℕ) : ZMod Ly)))})))

/-- Boundary defect-flipping unitary $\mathcal{U}_{\mathrm{flip}}$ (`eqn:U_flip_torus`). -/
noncomputable def uFlipTorus : unitary (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) :=
  czProd torusFlipCzEdges

/-- Inverse fusion starter $\mathcal{U}_s = \mathcal{U}_{\mathrm{flip}} \mathcal{U}'_s$. -/
noncomputable def uStartTorus : unitary (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) :=
  uFlipTorus * uSPrimeTorus

/-- Net $CZ$ edge set of $\mathcal{U}_s$ (`symmDiff torusFlipCzEdges torusSPrimeCzEdges`). -/
noncomputable def torusStartCzEdges : Finset (ExtQubit Lx Ly × ExtQubit Lx Ly) :=
  symmDiff torusFlipCzEdges torusSPrimeCzEdges

lemma uStartTorus_eq :
    (uStartTorus : unitary (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)) =
      czProd torusStartCzEdges * hadamardProd (torusBoundarySites.image ancIdx) := by
  rw [uStartTorus, uFlipTorus, uSPrimeTorus, ← mul_assoc, czProd_mul_czProd, torusStartCzEdges]

/-- Bulk inter-layer $CZ$ directions `{(1,0), (0,1), (1,1)}`. -/
def torusMoveDirs : Finset (TorusSite Lx Ly) := {(1, 0), (0, 1), (1, 1)}

/-- Boundary-layer $CZ$ factor $\mathcal{U}^0_m$ in `uMoveTorus m` (`0 ≤ m < Ly - 1`). -/
noncomputable def u0MoveTorus (m : ℕ) : unitary (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) :=
  czUnitary (physIdx (((m + 1 : ℕ) : ZMod Lx), 0)) (physIdx (((m + 2 : ℕ) : ZMod Lx), 0)) *
    czUnitary (physIdx (0, ((m + 1 : ℕ) : ZMod Ly))) (physIdx (0, ((m + 2 : ℕ) : ZMod Ly)))

/-- Repaired inter-layer $CZ$ edge set of $\mathcal{U}_{m, m+1}$. -/
noncomputable def torusMoveCzEdges (m : ℕ) : Finset (ExtQubit Lx Ly × ExtQubit Lx Ly) :=
  (((torusLayer (m + 1) \
      {(0, ((m + 1 : ℕ) : ZMod Ly)), (((m + 1 : ℕ) : ZMod Lx), 0)}).product
    torusMoveDirs).filter (fun p ↦ p.1 + p.2 ∉ torusLayer (m + 1))).image
      (fun p ↦ (physIdx p.1, physIdx (p.1 + p.2)))

/-- Inter-layer $CZ$ product of $\mathcal{U}_{m, m+1}$. -/
noncomputable def czInterLayerTorus (m : ℕ) : unitary (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) :=
  czProd (torusMoveCzEdges m)

/-- Sitewise Hadamard layer $\prod_{q \in L_k} H_q$. -/
noncomputable def hadamardLayerTorus (k : ℕ) : unitary (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) :=
  hadamardProd ((torusLayer k).image physIdx)

/-- Vertical $CX$ staircase along column $m + 1$ in $\mathcal{U}_{m, m+1}$. -/
noncomputable def cxVerticalLayerTorus (m : ℕ) :
    unitary (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) :=
  cxStaircase (m + 2) Ly (fun k : ℕ ↦ physIdx (((m + 1 : ℕ) : ZMod Lx), (k : ZMod Ly)))

/-- Horizontal $CX$ staircase along row $m + 1$ in $\mathcal{U}_{m, m+1}$. -/
noncomputable def cxHorizontalLayerTorus (m : ℕ) :
    unitary (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) :=
  cxStaircase (m + 2) Lx (fun k : ℕ ↦ physIdx ((k : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly)))

/-- Repaired movement operator $\mathcal{U}_{m, m+1}$ for `0 ≤ m < Ly - 1`. -/
noncomputable def uMoveTorus (m : ℕ) : unitary (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) :=
  u0MoveTorus m * czInterLayerTorus m * hadamardLayerTorus (m + 1) *
    cxVerticalLayerTorus m * cxHorizontalLayerTorus m

/-- Prefix product `uMoveTorus (m - 1) * ... * uMoveTorus 0`. -/
noncomputable def uMoveSeq (m : ℕ) : unitary (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) :=
  (List.range m).foldr (fun k acc ↦ acc * uMoveTorus k) 1

lemma uMoveSeq_zero : (uMoveSeq 0 : unitary (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)) = 1 := by
  simp [uMoveSeq]

lemma uMoveSeq_succ (m : ℕ) :
    (uMoveSeq (m + 1) : unitary (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)) =
      uMoveTorus m * uMoveSeq m := by
  rw [uMoveSeq, List.range_succ, List.foldr_concat, one_mul,
    foldr_mul_unitary (fun k ↦ uMoveTorus k)]; rfl

/-- Repaired final boundary layer $\mathcal{U}_{L_y - 1, 0}$ (`uFinalTorus`). -/
noncomputable def uFinalTorus : unitary (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) :=
  hadamardLayerTorus Ly * cxStaircase (Ly + 1) Lx (fun k ↦ physIdx ((k : ZMod Lx), 0))

/-- Complete bulk defect-movement unitary $\mathcal{U}_{\mathrm{final}} \mathcal{U}_{L_y-2}
\cdots \mathcal{U}_0$. -/
noncomputable def uBulkTorus : unitary (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) :=
  uFinalTorus * uMoveSeq (Ly - 1)

/-- Tear-fixing edges `CX_{phys q, anc q}` over `q ∈ L₀`. -/
noncomputable def torusFinish1Edges : Finset (ExtQubit Lx Ly × ExtQubit Lx Ly) :=
  torusBoundarySites.image (fun s ↦ (physIdx s.1, ancIdx s))

lemma torusFinish1Edges_htc :
    ∀ e₁ ∈ (torusFinish1Edges : Finset (ExtQubit Lx Ly × ExtQubit Lx Ly)),
      ∀ e₂ ∈ (torusFinish1Edges : Finset (ExtQubit Lx Ly × ExtQubit Lx Ly)), e₁.2 ≠ e₂.1 := by
  rintro e₁ h₁ e₂ h₂; rcases Finset.mem_image.mp h₁ with ⟨s₁, _, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨s₂, _, rfl⟩; exact ancIdx_ne_physIdx s₁ s₂.1

/-- First finish unitary $\mathcal{U}^{(1)}_f = \prod_{q \in L_0} C^{\sf x}_{q, \bar q}$. -/
noncomputable def uFinish1Torus : unitary (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) :=
  cxDisjointProd torusFinish1Edges torusFinish1Edges_htc

/-- Ancilla star edges `CX_{anc s, anc(0,0)}` for `s ≠ (0,0)`. -/
noncomputable def torusFinish2StarEdges : Finset (ExtQubit Lx Ly × ExtQubit Lx Ly) :=
  (torusBoundarySites.filter (fun s : BoundarySite Lx Ly ↦ s.1 ≠ (0, 0))).image
    (fun s ↦ (ancIdx s, ancIdx ⟨(0, 0), Or.inl rfl⟩))

lemma torusFinish2StarEdges_htc :
    ∀ e₁ ∈ (torusFinish2StarEdges : Finset (ExtQubit Lx Ly × ExtQubit Lx Ly)),
      ∀ e₂ ∈ (torusFinish2StarEdges : Finset (ExtQubit Lx Ly × ExtQubit Lx Ly)), e₁.2 ≠ e₂.1 := by
  rintro e₁ h₁ e₂ h₂; rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨_, hs₂, rfl⟩
  exact fun h ↦ (Finset.mem_filter.mp hs₂).2 (congr_arg Subtype.val (ancIdx_inj.mp h)).symm

/-- Second finish unitary $\mathcal{U}^{(2)}_f$ (`eqn:uf_2`, L3118). -/
noncomputable def uFinish2Torus : unitary (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) :=
  cxDisjointProd torusFinish2StarEdges torusFinish2StarEdges_htc *
    cxStaircase 2 Ly (fun k ↦ ancIdx ⟨(0, (k : ZMod Ly)), Or.inl rfl⟩) *
    cxStaircase 2 Lx (fun k ↦ ancIdx ⟨((k : ZMod Lx), 0), Or.inr rfl⟩)

/-- Combined finish unitary $\mathcal{U}_f = \mathcal{U}^{(2)}_f \mathcal{U}^{(1)}_f$. -/
noncomputable def uFinishTorus : unitary (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) :=
  uFinish2Torus * uFinish1Torus

/-- Full torus duality circuit $\mathcal{U}_{\mathrm{torus}}$. -/
noncomputable def uTorus : unitary (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) :=
  uFinishTorus * uBulkTorus * uStartTorus

/-- Inverse-direction duality unitary
$\mathcal{U}_{\mathrm{EM}} = \mathcal{U}_{\mathrm{torus}}^\dagger$. -/
noncomputable def uTorusEM : unitary (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) := star uTorus

/-- Physical sites coupled to boundary ancilla `s` by `uStartTorus`. -/
def startCzPhysNb (s : BoundarySite Lx Ly) : Finset (TorusSite Lx Ly) :=
  if s.1 = (0, 0) then {(1, 0), (0, 1), (1, 1)}
  else if s.1.2 = 0 then {(s.1.1, 1), (s.1.1 + 1, 1)} else {(1, s.1.2), (1, s.1.2 + 1)}

/-- Boundary ancillas coupled to physical site `q` by `uStartTorus`. -/
def startCzAncNb (q : TorusSite Lx Ly) : Finset (BoundarySite Lx Ly) :=
  torusBoundarySites.filter (fun s ↦ q ∈ startCzPhysNb s)

/-- Physical sites coupled to boundary ancilla `s` by `uFlipTorus`. -/
def flipCzPhysNb (s : BoundarySite Lx Ly) : Finset (TorusSite Lx Ly) :=
  if s.1 = (0, 0) then {(0, 0)}
  else if s.1.2 = 0 then {s.1, s.1 + (1, 0)} else {s.1, s.1 + (0, 1)}

/-- Set-level $X$-support after `cxVerticalLayerTorus m * cxHorizontalLayerTorus m`. -/
noncomputable def moveCxX (m : ℕ) (sx : Finset (ExtQubit Lx Ly)) : Finset (ExtQubit Lx Ly) :=
  cxStaircaseXSet (m + 2) Ly (fun k : ℕ ↦ physIdx (((m + 1 : ℕ) : ZMod Lx), (k : ZMod Ly)))
    (cxStaircaseXSet (m + 2) Lx
      (fun k : ℕ ↦ physIdx ((k : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly))) sx)

/-- Set-level $Z$-support after `cxVerticalLayerTorus m * cxHorizontalLayerTorus m`. -/
noncomputable def moveCxZ (m : ℕ) (sz : Finset (ExtQubit Lx Ly)) : Finset (ExtQubit Lx Ly) :=
  cxStaircaseZSet (m + 2) Ly (fun k : ℕ ↦ physIdx (((m + 1 : ℕ) : ZMod Lx), (k : ZMod Ly)))
    (cxStaircaseZSet (m + 2) Lx
      (fun k : ℕ ↦ physIdx ((k : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly))) sz)

/-- Set-level $X$-support after `uMoveTorus m`. -/
noncomputable def moveOutX (m : ℕ) (sx sz : Finset (ExtQubit Lx Ly)) : Finset (ExtQubit Lx Ly) :=
  symmDiff (moveCxX m sx)
    (((torusLayer (m + 1)).image physIdx) ∩ symmDiff (moveCxX m sx) (moveCxZ m sz))

/-- Set-level $Z$-support after `hadamardLayerTorus (m + 1) * cxV * cxH`. -/
noncomputable def moveHZ (m : ℕ) (sx sz : Finset (ExtQubit Lx Ly)) : Finset (ExtQubit Lx Ly) :=
  symmDiff (moveCxZ m sz)
    (((torusLayer (m + 1)).image physIdx) ∩ symmDiff (moveCxX m sx) (moveCxZ m sz))

/-- Set-level $Z$-support after `uMoveTorus m`. -/
noncomputable def moveOutZ (m : ℕ) (sx sz : Finset (ExtQubit Lx Ly)) : Finset (ExtQubit Lx Ly) :=
  let hx := moveOutX m sx sz
  let hz1 := symmDiff (moveHZ m sx sz) (symmDiffFold (torusMoveCzEdges m)
    (fun e ↦ symmDiff (if e.1 ∈ hx then {e.2} else ∅) (if e.2 ∈ hx then {e.1} else ∅)))
  let e1 : ExtQubit Lx Ly × ExtQubit Lx Ly :=
    (physIdx (((m + 1 : ℕ) : ZMod Lx), 0), physIdx (((m + 2 : ℕ) : ZMod Lx), 0))
  let e2 : ExtQubit Lx Ly × ExtQubit Lx Ly :=
    (physIdx (0, ((m + 1 : ℕ) : ZMod Ly)), physIdx (0, ((m + 2 : ℕ) : ZMod Ly)))
  let hz2 := symmDiff (symmDiff hz1 (if e2.1 ∈ hx then {e2.2} else ∅))
    (if e2.2 ∈ hx then {e2.1} else ∅)
  symmDiff (symmDiff hz2 (if e1.1 ∈ hx then {e1.2} else ∅)) (if e1.2 ∈ hx then {e1.1} else ∅)

omit [NeZero Lx] [NeZero Ly] in
lemma torusPlaqOffsets_def :
    (torusPlaqOffsets (Lx := Lx) (Ly := Ly)) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by rfl
lemma torusSPrimeCzEdges_def : (torusSPrimeCzEdges (Lx := Lx) (Ly := Ly)) =
    (torusBoundarySites.product torusPlaqOffsets).image
      (fun p ↦ (ancIdx p.1, physIdx (p.1.1 + p.2))) := by rfl
lemma uSPrimeTorus_def : (uSPrimeTorus (Lx := Lx) (Ly := Ly)) =
    czProd torusSPrimeCzEdges * hadamardProd (torusBoundarySites.image ancIdx) := by rfl
lemma torusFlipCzEdges_def : (torusFlipCzEdges (Lx := Lx) (Ly := Ly)) =
    insert (ancIdx ⟨(0, 0), Or.inl rfl⟩, physIdx (0, 0))
      (((Finset.Ico 1 Lx).biUnion (fun k ↦
          {(ancIdx ⟨((k : ZMod Lx), 0), Or.inr rfl⟩, physIdx ((k : ZMod Lx), 0)),
           (ancIdx ⟨((k : ZMod Lx), 0), Or.inr rfl⟩, physIdx (((k + 1 : ℕ) : ZMod Lx), 0))})) ∪
       ((Finset.Ico 1 Ly).biUnion (fun k ↦
          {(ancIdx ⟨(0, (k : ZMod Ly)), Or.inl rfl⟩, physIdx (0, (k : ZMod Ly))),
           (ancIdx ⟨(0, (k : ZMod Ly)), Or.inl rfl⟩,
            physIdx (0, ((k + 1 : ℕ) : ZMod Ly)))}))) := by rfl
lemma uFlipTorus_def :
    (uFlipTorus (Lx := Lx) (Ly := Ly)) = czProd torusFlipCzEdges := by rfl
lemma uStartTorus_def :
    (uStartTorus (Lx := Lx) (Ly := Ly)) = uFlipTorus * uSPrimeTorus := by rfl
lemma torusStartCzEdges_def :
    (torusStartCzEdges (Lx := Lx) (Ly := Ly)) =
      symmDiff torusFlipCzEdges torusSPrimeCzEdges := by rfl
omit [NeZero Lx] [NeZero Ly] in
lemma torusMoveDirs_def :
    (torusMoveDirs (Lx := Lx) (Ly := Ly)) = {(1, 0), (0, 1), (1, 1)} := by rfl
lemma u0MoveTorus_def (m : ℕ) : (u0MoveTorus (Lx := Lx) (Ly := Ly) m) =
    czUnitary (physIdx (((m + 1 : ℕ) : ZMod Lx), 0)) (physIdx (((m + 2 : ℕ) : ZMod Lx), 0)) *
      czUnitary (physIdx (0, ((m + 1 : ℕ) : ZMod Ly)))
        (physIdx (0, ((m + 2 : ℕ) : ZMod Ly))) := by rfl
lemma torusMoveCzEdges_def (m : ℕ) : (torusMoveCzEdges (Lx := Lx) (Ly := Ly) m) =
    (((torusLayer (m + 1) \
        {(0, ((m + 1 : ℕ) : ZMod Ly)), (((m + 1 : ℕ) : ZMod Lx), 0)}).product
      torusMoveDirs).filter (fun p ↦ p.1 + p.2 ∉ torusLayer (m + 1))).image
        (fun p ↦ (physIdx p.1, physIdx (p.1 + p.2))) := by rfl
lemma czInterLayerTorus_def (m : ℕ) :
    (czInterLayerTorus (Lx := Lx) (Ly := Ly) m) = czProd (torusMoveCzEdges m) := by rfl
lemma hadamardLayerTorus_def (k : ℕ) :
    (hadamardLayerTorus (Lx := Lx) (Ly := Ly) k) =
      hadamardProd ((torusLayer k).image physIdx) := by rfl
lemma cxVerticalLayerTorus_def (m : ℕ) : (cxVerticalLayerTorus (Lx := Lx) (Ly := Ly) m) =
    cxStaircase (m + 2) Ly (fun k : ℕ ↦ physIdx (((m + 1 : ℕ) : ZMod Lx), (k : ZMod Ly))) := by rfl
lemma cxHorizontalLayerTorus_def (m : ℕ) : (cxHorizontalLayerTorus (Lx := Lx) (Ly := Ly) m) =
    cxStaircase (m + 2) Lx (fun k : ℕ ↦ physIdx ((k : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly))) := by rfl
lemma uMoveTorus_def (m : ℕ) : (uMoveTorus (Lx := Lx) (Ly := Ly) m) =
    u0MoveTorus m * czInterLayerTorus m * hadamardLayerTorus (m + 1) *
      cxVerticalLayerTorus m * cxHorizontalLayerTorus m := by rfl
lemma uMoveSeq_def (m : ℕ) : (uMoveSeq (Lx := Lx) (Ly := Ly) m) =
    (List.range m).foldr (fun k acc ↦ acc * uMoveTorus k) 1 := by rfl
lemma uFinalTorus_def : (uFinalTorus (Lx := Lx) (Ly := Ly)) =
    hadamardLayerTorus Ly * cxStaircase (Ly + 1) Lx (fun k ↦ physIdx ((k : ZMod Lx), 0)) := by rfl
lemma uBulkTorus_def :
    (uBulkTorus (Lx := Lx) (Ly := Ly)) = uFinalTorus * uMoveSeq (Ly - 1) := by rfl
lemma torusFinish1Edges_def : (torusFinish1Edges (Lx := Lx) (Ly := Ly)) =
    torusBoundarySites.image (fun s ↦ (physIdx s.1, ancIdx s)) := by rfl
lemma uFinish1Torus_def : (uFinish1Torus (Lx := Lx) (Ly := Ly)) =
    cxDisjointProd torusFinish1Edges torusFinish1Edges_htc := by rfl
lemma torusFinish2StarEdges_def : (torusFinish2StarEdges (Lx := Lx) (Ly := Ly)) =
    (torusBoundarySites.filter (fun s : BoundarySite Lx Ly ↦ s.1 ≠ (0, 0))).image
      (fun s ↦ (ancIdx s, ancIdx ⟨(0, 0), Or.inl rfl⟩)) := by rfl
lemma uFinish2Torus_def : (uFinish2Torus (Lx := Lx) (Ly := Ly)) =
    cxDisjointProd torusFinish2StarEdges torusFinish2StarEdges_htc *
      cxStaircase 2 Ly (fun k ↦ ancIdx ⟨(0, (k : ZMod Ly)), Or.inl rfl⟩) *
      cxStaircase 2 Lx (fun k ↦ ancIdx ⟨((k : ZMod Lx), 0), Or.inr rfl⟩) := by rfl
lemma uFinishTorus_def :
    (uFinishTorus (Lx := Lx) (Ly := Ly)) = uFinish2Torus * uFinish1Torus := by rfl
lemma uTorus_def :
    (uTorus (Lx := Lx) (Ly := Ly)) = uFinishTorus * uBulkTorus * uStartTorus := by rfl
lemma uTorusEM_def : (uTorusEM (Lx := Lx) (Ly := Ly)) = star uTorus := by rfl
omit [NeZero Lx] [NeZero Ly] in
lemma startCzPhysNb_def (s : BoundarySite Lx Ly) : startCzPhysNb s =
    if s.1 = (0, 0) then {(1, 0), (0, 1), (1, 1)}
    else if s.1.2 = 0 then {(s.1.1, 1), (s.1.1 + 1, 1)}
    else {(1, s.1.2), (1, s.1.2 + 1)} := by rfl
lemma startCzAncNb_def (q : TorusSite Lx Ly) : startCzAncNb q =
    torusBoundarySites.filter (fun s ↦ q ∈ startCzPhysNb s) := by rfl
omit [NeZero Lx] [NeZero Ly] in
lemma flipCzPhysNb_def (s : BoundarySite Lx Ly) : flipCzPhysNb s =
    if s.1 = (0, 0) then {(0, 0)}
    else if s.1.2 = 0 then {s.1, s.1 + (1, 0)} else {s.1, s.1 + (0, 1)} := by rfl
lemma moveCxX_def (m : ℕ) (sx : Finset (ExtQubit Lx Ly)) : moveCxX m sx =
    cxStaircaseXSet (m + 2) Ly (fun k : ℕ ↦ physIdx (((m + 1 : ℕ) : ZMod Lx), (k : ZMod Ly)))
      (cxStaircaseXSet (m + 2) Lx
        (fun k : ℕ ↦ physIdx ((k : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly))) sx) := by rfl
lemma moveCxZ_def (m : ℕ) (sz : Finset (ExtQubit Lx Ly)) : moveCxZ m sz =
    cxStaircaseZSet (m + 2) Ly (fun k : ℕ ↦ physIdx (((m + 1 : ℕ) : ZMod Lx), (k : ZMod Ly)))
      (cxStaircaseZSet (m + 2) Lx
        (fun k : ℕ ↦ physIdx ((k : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly))) sz) := by rfl
lemma moveOutX_def (m : ℕ) (sx sz : Finset (ExtQubit Lx Ly)) : moveOutX m sx sz =
    symmDiff (moveCxX m sx)
      (((torusLayer (m + 1)).image physIdx) ∩ symmDiff (moveCxX m sx) (moveCxZ m sz)) := by rfl
lemma moveHZ_def (m : ℕ) (sx sz : Finset (ExtQubit Lx Ly)) : moveHZ m sx sz =
    symmDiff (moveCxZ m sz)
      (((torusLayer (m + 1)).image physIdx) ∩ symmDiff (moveCxX m sx) (moveCxZ m sz)) := by rfl
lemma moveOutZ_def (m : ℕ) (sx sz : Finset (ExtQubit Lx Ly)) : moveOutZ m sx sz =
    let hx := moveOutX m sx sz
    let hz1 := symmDiff (moveHZ m sx sz) (symmDiffFold (torusMoveCzEdges m)
      (fun e ↦ symmDiff (if e.1 ∈ hx then {e.2} else ∅) (if e.2 ∈ hx then {e.1} else ∅)))
    let e1 : ExtQubit Lx Ly × ExtQubit Lx Ly :=
      (physIdx (((m + 1 : ℕ) : ZMod Lx), 0), physIdx (((m + 2 : ℕ) : ZMod Lx), 0))
    let e2 : ExtQubit Lx Ly × ExtQubit Lx Ly :=
      (physIdx (0, ((m + 1 : ℕ) : ZMod Ly)), physIdx (0, ((m + 2 : ℕ) : ZMod Ly)))
    let hz2 := symmDiff (symmDiff hz1 (if e2.1 ∈ hx then {e2.2} else ∅))
      (if e2.2 ∈ hx then {e2.1} else ∅)
    symmDiff (symmDiff hz2 (if e1.1 ∈ hx then {e1.2} else ∅))
      (if e1.2 ∈ hx then {e1.1} else ∅) := by rfl

end TorusUnitaryCircuit

end Papers.arxiv_2512_21436
