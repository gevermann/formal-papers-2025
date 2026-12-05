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

public import Papers.arxiv_2512_21436.TorusBulkAction

/-!
# Torus Intermediate Defect-Motion and Tear Hamiltonians

Formalizes intermediate defect-movement Hamiltonians on `extSpace Lx Ly` from Supplemental
Material Sec. II.D (`NEW-PRL.tex` L2584–2629, L2997–3008, `eqn:plaq_terms` L3018–3022) under
standard Lean axioms: general step `m` (`1 ≤ m < Ly - 1`) and wrapped `m = Ly - 1`, step `m = 1`
(7-region decomposition with repaired $\hat x/\hat y$ indices), and full sweep (`torusTearHam Ly`).
-/

public section

namespace Papers.arxiv_2512_21436

open QuantumInformation

section LocalHelpers

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

private lemma zmod_one_ne {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  simpa using zmod_natCast_ne_zero (n := n) (k := 1) le_rfl (by omega)
private lemma zmod_natCast_ne_one {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    ((k : ℕ) : ZMod n) ≠ 1 := fun h ↦ absurd (congr_arg ZMod.val h) <| by
  rw [ZMod.val_natCast_of_lt hkn, ZMod.val_one'' (by omega)]; omega
private lemma zmod_neg_one_val' {n : ℕ} (hn : 1 ≤ n) : (-1 : ZMod n).val = n - 1 := by
  rw [← zero_sub (1 : ZMod n), ← ZMod.natCast_self (n := n), ← Nat.cast_one, ← Nat.cast_sub hn,
    ZMod.val_natCast_of_lt (by omega)]
private lemma zmod_sub_one_val' {n : ℕ} [NeZero n] {a : ZMod n} (ha : a ≠ 0) :
    (a - 1).val = a.val - 1 := by
  have := zmod_val_mem_Ico ha; nth_rw 1 [← ZMod.natCast_zmod_val a]
  rw [← Nat.cast_one, ← Nat.cast_sub (by omega), ZMod.val_natCast_of_lt (by omega)]
private lemma zmod_val_inj {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  simpa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congr_arg ZMod.val h
private lemma zmod_ne_sub_one {n : ℕ} (hn : 2 ≤ n) (x : ZMod n) : x ≠ x - 1 :=
  fun h ↦ zmod_one_ne hn (by linear_combination h)
private lemma pauliZProd_triple {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pauliZProd ({a, b, c} : Finset (Fin n)) = pauliZOp a * pauliZOp b * pauliZOp c := by
  rw [pauliZProd_insert_notMem (by simp [hab, hac]), pauliZProd_insert_notMem
    (by simpa using hbc), pauliZProd_singleton, mul_assoc]
private lemma pauliZProd_pair_phys' {a b : TorusSite Lx Ly} (hab : a ≠ b) :
    pauliZProd ({physIdx a, physIdx b} : Finset (ExtQubit Lx Ly)) = extZ a * extZ b := by
  rw [pauliZProd_insert_notMem (by simpa [physIdx_inj] using hab), pauliZProd_singleton,
    extZ_def, extZ_def]
private lemma pauliZProd_pair_anc' {a b : BoundarySite Lx Ly} (hab : a ≠ b) :
    pauliZProd ({ancIdx a, ancIdx b} : Finset (ExtQubit Lx Ly)) = ancZ a * ancZ b := by
  rw [pauliZProd_insert_notMem (by simpa [ancIdx_inj] using hab), pauliZProd_singleton,
    ancZ_def, ancZ_def]
omit [NeZero Lx] [NeZero Ly] in private lemma plaquetteCorners_eq (a : ZMod Lx) (b : ZMod Ly) :
    plaquetteCorners (a, b) = {(a, b), (a + 1, b), (a, b + 1), (a + 1, b + 1)} := by
  simp [plaquetteCorners_def, Prod.mk_add_mk]
private lemma notMem_torusU_of_coord (hLxLy : Ly ≤ Lx) {m : ℕ} (hm : m < Ly) {a : ZMod Lx}
    {b : ZMod Ly} (ha : a = 0 ∨ m + 1 ≤ a.val) (hb : b = 0 ∨ m + 1 ≤ b.val) :
    (a, b) ∉ torusU m := by
  rw [mem_torusU_iff hLxLy hm]; dsimp only
  rintro (⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨ha0, hb0, h⟩)
  · rcases hb with rfl | _ <;> [simp at h1; omega]
  · rcases ha with rfl | _ <;> [simp at h1; omega]
  · rcases ha with rfl | _; (· exact ha0 rfl); rcases hb with rfl | _; (· exact hb0 rfl); omega
private lemma mem_torusU_left (hLxLy : Ly ≤ Lx) {m : ℕ} (hm1 : 1 ≤ m) (hm : m < Ly)
    (b : ZMod Ly) : ((m : ZMod Lx), b) ∈ torusU m := by
  rw [mem_torusU_iff hLxLy hm]; have hmv := ZMod.val_natCast_of_lt (n := Lx) (by omega : m < Lx)
  exact if hb : b = 0 then Or.inr (Or.inl ⟨hb, hmv.symm ▸ hm1, hmv.le⟩) else Or.inr (Or.inr
    ⟨zmod_natCast_ne_zero (by omega) (by omega), hb, min_le_iff.mpr (Or.inl hmv.le)⟩)
private lemma mem_torusU_right (hLxLy : Ly ≤ Lx) {m : ℕ} (hm1 : 1 ≤ m) (hm : m < Ly)
    (a : ZMod Lx) : (a, (m : ZMod Ly)) ∈ torusU m := by
  rw [mem_torusU_iff hLxLy hm]; have hmv := ZMod.val_natCast_of_lt (n := Ly) (by omega : m < Ly)
  exact if ha : a = 0 then Or.inl ⟨ha, hmv.symm ▸ hm1, hmv.le⟩ else Or.inr (Or.inr
    ⟨ha, zmod_natCast_ne_zero (by omega) (by omega), min_le_iff.mpr (Or.inr hmv.le)⟩)
private lemma mem_torusU_1 (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) {a : ZMod Lx} {b : ZMod Ly}
    (h : a = 1 ∨ b = 1) : (a, b) ∈ torusU 1 :=
  h.elim (fun ha ↦ ha ▸ Nat.cast_one (R := ZMod Lx) ▸ mem_torusU_left hLxLy le_rfl (by omega) b)
    (fun hb ↦ hb ▸ Nat.cast_one (R := ZMod Ly) ▸ mem_torusU_right hLxLy le_rfl (by omega) a)
private lemma mem_torusU_x0 (hLxLy : Ly ≤ Lx) {m k : ℕ} (hm : m < Ly) (hk1 : 1 ≤ k)
    (hkm : k ≤ m) : ((k : ZMod Lx), (0 : ZMod Ly)) ∈ torusU m := (mem_torusU_iff hLxLy hm _).mpr <|
  Or.inr (Or.inl ⟨rfl, by rw [ZMod.val_natCast_of_lt (by omega)]; exact ⟨hk1, hkm⟩⟩)
private lemma mem_torusU_0y (hLxLy : Ly ≤ Lx) {m k : ℕ} (hm : m < Ly) (hk1 : 1 ≤ k)
    (hkm : k ≤ m) : ((0 : ZMod Lx), (k : ZMod Ly)) ∈ torusU m := (mem_torusU_iff hLxLy hm _).mpr <|
  Or.inl ⟨rfl, by rw [ZMod.val_natCast_of_lt (by omega)]; exact ⟨hk1, hkm⟩⟩
private lemma moveX_mem {m : ℕ} {q : TorusSite Lx Ly} (hq : q ∈ torusU m) :
    moveSeqExtXTarget (Lx := Lx) (Ly := Ly) m q = pauliZProd (((plaquetteCorners (q - (1, 1)) \
      (startCzAncNb q).image Subtype.val)).image physIdx) :=
  moveSeqExtXTarget_def m q ▸ ite_eq_left_iff.mpr fun h ↦ absurd hq h
private lemma moveX_notMem {m : ℕ} {q : TorusSite Lx Ly} (hq : q ∉ torusU m) :
    moveSeqExtXTarget (Lx := Lx) (Ly := Ly) m q =
      extX q * pauliZProd ((plaquetteCorners (q - (1, 1)) ∩ torusU m).image physIdx) :=
  moveSeqExtXTarget_def m q ▸ ite_eq_right_iff.mpr fun h ↦ absurd h hq
private lemma movePlaq_x0 {m : ℕ} {k : ZMod Lx} (hk0 : k ≠ 0) :
    moveSeqExtPlaqTarget (Lx := Lx) (Ly := Ly) m (k, 0) = if k.val ≤ m then
      ancX ⟨(k, 0), Or.inr rfl⟩ * extX (k, 0) else
      ancX ⟨(k, 0), Or.inr rfl⟩ * extZ (k, 0) * extZ (k + 1, 0) := by
  rw [moveSeqExtPlaqTarget_def, ite_eq_right_iff.mpr (by simp [hk0]), dite_eq_left rfl]
  split_ifs <;> simp [Prod.mk_add_mk]
private lemma movePlaq_0y {m : ℕ} {k : ZMod Ly} (hk0 : k ≠ 0) :
    moveSeqExtPlaqTarget (Lx := Lx) (Ly := Ly) m (0, k) = if k.val ≤ m then
      ancX ⟨(0, k), Or.inl rfl⟩ * extX (0, k) else
      ancX ⟨(0, k), Or.inl rfl⟩ * extZ (0, k) * extZ (0, k + 1) := by
  rw [moveSeqExtPlaqTarget_def, ite_eq_right_iff.mpr (by simp [hk0]), dite_eq_right hk0,
    dite_eq_left rfl]; split_ifs <;> simp [Prod.mk_add_mk]
private lemma movePlaq_bulk_notMem {m : ℕ} {q : TorusSite Lx Ly} (hx : q.1 ≠ 0) (hy : q.2 ≠ 0)
    (hqU : q ∉ torusU m) : moveSeqExtPlaqTarget (Lx := Lx) (Ly := Ly) m q = extBarePlaquette q := by
  rw [moveSeqExtPlaqTarget_def, ite_eq_right_iff.mpr (by simp [Prod.ext_iff, hx]),
    dite_eq_right hy, dite_eq_right hx, ite_eq_right_iff.mpr (fun h ↦ absurd h hqU)]
private lemma torusL0_sum_split (hLy : 2 ≤ Ly) (hLxLy : Ly ≤ Lx) {M : Type*} [AddCommMonoid M]
    (f : TorusSite Lx Ly → M) : (∑ q ∈ (torusL0 : Finset (TorusSite Lx Ly)), f q) = f (0, 0) +
      f (1, 0) + f (0, 1) + (∑ k ∈ Finset.Ico 2 Lx, f ((k : ZMod Lx), 0)) +
      (∑ k ∈ Finset.Ico 2 Ly, f (0, (k : ZMod Ly))) := by
  have h := sum_torusSite_decompose hLy hLxLy (fun q ↦ if q ∈ torusL0 then f q else 0)
  have hdisj : ∀ s : Finset (TorusSite Lx Ly), (s \ torusL0) ∩ torusL0 = ∅ :=
    fun _ ↦ Finset.disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_left
  simp_rw [Finset.sum_ite_mem] at h; simp only [Finset.univ_inter, hdisj, Finset.sum_empty,
    Finset.sum_const_zero, add_zero, mem_torusL0, or_true, true_or, ↓reduceIte] at h; exact h
private lemma sum_Ico_split {M : Type*} [AddCommMonoid M] {a b n : ℕ} (hab : a ≤ b) (hbn : b < n)
    (f : ℕ → M) : (∑ k ∈ Finset.Ico a n, f k) = (∑ k ∈ Finset.Icc a b, f k) +
      ∑ k ∈ Finset.Ico (b + 1) n, f k := by
  rw [← Finset.sum_Ico_consecutive f (by omega : a ≤ b + 1) hbn,
    show Finset.Ico a (b + 1) = Finset.Icc a b by ext; simp]
private lemma sum_Icc_succ_bot {M : Type*} [AddCommMonoid M] {a b : ℕ} (hab : a ≤ b)
    (f : ℕ → M) : (∑ k ∈ Finset.Icc a b, f k) = f a + ∑ k ∈ Finset.Icc (a + 1) b, f k := by
  rw [show Finset.Icc a b = insert a (Finset.Icc (a + 1) b) by ext; simp; omega,
    Finset.sum_insert (by simp)]
private lemma torusU_sdiff_torusL0_eq_biUnion (m : ℕ) : (torusU (Lx := Lx) (Ly := Ly) m) \ torusL0 =
    (Finset.Icc 1 m).biUnion (fun l ↦ torusLayer l \ torusL0) := by
  induction m with
  | zero => simp [torusU_zero]
  | succ m ih => rw [torusU_succ, Finset.union_sdiff_distrib, ih, show Finset.Icc 1 (m + 1) =
      insert (m + 1) (Finset.Icc 1 m) by ext; simp; omega, Finset.biUnion_insert, Finset.union_comm]
private lemma sum_torusLayer_sdiff_torusL0 (hLxLy : Ly ≤ Lx) {l : ℕ} (hl1 : 1 ≤ l)
    (hlLy : l < Ly) {M : Type*} [AddCommMonoid M] (f : TorusSite Lx Ly → M) :
    (∑ q ∈ torusLayer l \ torusL0, f q) = f ((l : ZMod Lx), (l : ZMod Ly)) +
      (∑ k ∈ Finset.Ico (l + 1) Ly, f ((l : ZMod Lx), (k : ZMod Ly))) +
      (∑ k ∈ Finset.Ico (l + 1) Lx, f ((k : ZMod Lx), (l : ZMod Ly))) := by
  have hLx : l < Lx := by omega
  let sy := (Finset.Ico (l + 1) Ly).image fun k : ℕ ↦ ((l : ZMod Lx), (k : ZMod Ly))
  let sx := (Finset.Ico (l + 1) Lx).image fun k : ℕ ↦ ((k : ZMod Lx), (l : ZMod Ly))
  have hset : (torusLayer (Lx := Lx) (Ly := Ly) l) \ torusL0 =
      insert ((l : ZMod Lx), (l : ZMod Ly)) (sy ∪ sx) := by
    ext q; simp only [sy, sx, mem_torusLayer_sdiff_torusL0 hl1 hlLy, Finset.mem_insert,
      Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
    refine ⟨fun hmin ↦ ?_, by rintro (rfl | ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩) <;>
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] <;> omega⟩
    have h1 := ZMod.natCast_zmod_val q.1; have h2 := ZMod.natCast_zmod_val q.2
    rcases (by omega : (q.1.val = l ∧ q.2.val = l) ∨ (q.1.val = l ∧ l + 1 ≤ q.2.val) ∨
      (q.2.val = l ∧ l + 1 ≤ q.1.val)) with ⟨e1, e2⟩ | ⟨e1, hk⟩ | ⟨e2, hk⟩
    · exact Or.inl (Prod.ext (e1 ▸ h1.symm) (e2 ▸ h2.symm))
    · exact Or.inr (Or.inl ⟨q.2.val, ⟨hk, ZMod.val_lt _⟩, Prod.ext (e1 ▸ h1) h2⟩)
    · exact Or.inr (Or.inr ⟨q.1.val, ⟨hk, ZMod.val_lt _⟩, Prod.ext h1 (e2 ▸ h2)⟩)
  have hnot : ((l : ZMod Lx), (l : ZMod Ly)) ∉ sy ∪ sx := by
    simp only [sy, sx, Finset.mem_union, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
    rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩) <;> [exact absurd (zmod_val_inj hk.2 hlLy h.2) (by omega);
      exact absurd (zmod_val_inj hk.2 hLx h.1) (by omega)]
  have hdisj : Disjoint sy sx := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨k, hk, he⟩; rw [Finset.mem_Ico] at hk
    exact absurd (zmod_val_inj hLx hk.2 (Prod.ext_iff.mp he).1.symm) (by omega)
  rw [hset, Finset.sum_insert hnot, Finset.sum_union hdisj, Finset.sum_image (fun _ a _ b h ↦
    zmod_val_inj (Finset.mem_Ico.mp a).2 (Finset.mem_Ico.mp b).2 (Prod.ext_iff.mp h).2),
    Finset.sum_image (fun _ a _ b h ↦ zmod_val_inj (Finset.mem_Ico.mp a).2
      (Finset.mem_Ico.mp b).2 (Prod.ext_iff.mp h).1), ← add_assoc]
private lemma coord_zero_or_ge_add_one {n m : ℕ} [NeZero n] (hn : 2 ≤ n) (hm : m + 2 ≤ n)
    {p q : ZMod n} (hq : q = 0 ∨ m + 2 ≤ q.val) (hpq : q = p ∨ q = p + 1) :
    p = 0 ∨ m + 1 ≤ p.val := by
  rcases hq with rfl | hge <;> rcases hpq with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (by rw [eq_neg_of_add_eq_zero_left h.symm, zmod_neg_one_val' (by omega)]; omega)
  · exact Or.inr (by omega)
  · by_cases hp0 : p = 0; (· exact Or.inl hp0)
    have := zmod_val_add_one hn (fun hz ↦ by rw [h, hz, ZMod.val_zero] at hge; omega)
    rw [← h] at this; exact Or.inr (by omega)
private lemma plaquetteCorners_disjoint_torusU (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) {m : ℕ}
    (hm : m < Ly - 1) {q : TorusSite Lx Ly} (hx : q.1 = 0 ∨ m + 2 ≤ q.1.val)
    (hy : q.2 = 0 ∨ m + 2 ≤ q.2.val) : plaquetteCorners (q - (1, 1)) ∩ torusU m = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  rcases Finset.mem_inter.mp hp with ⟨hpP, hpU⟩
  rcases mem_plaquetteCorners.mp hpP with rfl | rfl | rfl | rfl <;> exact notMem_torusU_of_coord
    hLxLy (by omega) (coord_zero_or_ge_add_one (by omega : 2 ≤ Lx) (by omega) hx (by simp))
    (coord_zero_or_ge_add_one (by omega : 2 ≤ Ly) (by omega) hy (by simp)) hpU
private lemma dual_1y_prod (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) {m : ℕ} {y : ZMod Ly} (hy1 : y ≠ 1)
    (hU : ((1 : ZMod Lx), y) ∈ torusU m) : moveSeqExtXTarget (Lx := Lx) (Ly := Ly) m (1, y) *
      pauliZProd ((startCzAncNb (1, y)).image ancIdx) = extZ (1, y) * extZ (1, y - 1) *
      ancZ ⟨(0, y), Or.inl rfl⟩ * ancZ ⟨(0, y - 1), Or.inl rfl⟩ := by
  have h1x := zmod_one_ne (n := Lx) (by omega); have hne := zmod_ne_sub_one (by omega : 2 ≤ Ly) y
  have hnb : startCzAncNb (Lx := Lx) (Ly := Ly) (1, y) = {⟨(0, y), Or.inl rfl⟩, ⟨(0, y - 1),
    Or.inl rfl⟩} := if hy0 : y = 0 then hy0.symm ▸ (by
      simpa using startCzAncNb_10 (Lx := Lx) (Ly := Ly) (by omega) hLy)
    else startCzAncNb_1y (by omega) hLy hy0 hy1
  rw [moveX_mem hU, show ((1 : ZMod Lx), y) - (1, 1) = (0, y - 1) by ext <;> simp,
    plaquetteCorners_eq, hnb]; simp only [zero_add, sub_add_cancel, Finset.image_insert,
    Finset.image_singleton]
  rw [Finset.insert_sdiff_of_mem _ (by simp), Finset.insert_sdiff_of_notMem _ (by simp [h1x]),
    Finset.insert_sdiff_of_mem _ (by simp), Finset.sdiff_eq_self_iff_disjoint.mpr (by simp [h1x]),
    Finset.pair_comm, Finset.image_insert, Finset.image_singleton, pauliZProd_pair_phys'
    (mt (congr_arg Prod.snd) hne), pauliZProd_pair_anc' (mt (congr_arg fun s : BoundarySite Lx Ly
    ↦ s.1.2) hne), ← mul_assoc]
private lemma dual_x1_prod (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) {m : ℕ} {x : ZMod Lx} (hx1 : x ≠ 1)
    (hU : (x, (1 : ZMod Ly)) ∈ torusU m) : moveSeqExtXTarget (Lx := Lx) (Ly := Ly) m (x, 1) *
      pauliZProd ((startCzAncNb (x, 1)).image ancIdx) = extZ (x, 1) * extZ (x - 1, 1) *
      ancZ ⟨(x, 0), Or.inr rfl⟩ * ancZ ⟨(x - 1, 0), Or.inr rfl⟩ := by
  have h1y := zmod_one_ne (n := Ly) (by omega); have hne := zmod_ne_sub_one (by omega : 2 ≤ Lx) x
  have hnb : startCzAncNb (Lx := Lx) (Ly := Ly) (x, 1) = {⟨(x, 0), Or.inr rfl⟩, ⟨(x - 1, 0),
    Or.inr rfl⟩} := if hx0 : x = 0 then hx0.symm ▸ (by
      simpa using startCzAncNb_01 (Lx := Lx) (Ly := Ly) (by omega) hLy)
    else startCzAncNb_x1 (by omega) hLy hx0 hx1
  rw [moveX_mem hU, show (x, (1 : ZMod Ly)) - (1, 1) = (x - 1, 0) by ext <;> simp,
    plaquetteCorners_eq, hnb]; simp only [sub_add_cancel, zero_add, Finset.image_insert,
    Finset.image_singleton]
  rw [Finset.insert_sdiff_of_mem _ (by simp), Finset.insert_sdiff_of_mem _ (by simp),
    Finset.insert_sdiff_of_notMem _ (by simp [h1y]), Finset.sdiff_eq_self_iff_disjoint.mpr
    (by simp [h1y]), Finset.pair_comm, Finset.image_insert, Finset.image_singleton,
    pauliZProd_pair_phys' (mt (congr_arg Prod.fst) hne), pauliZProd_pair_anc' (mt (congr_arg fun
    s : BoundarySite Lx Ly ↦ s.1.1) hne), ← mul_assoc]
private lemma inter_vert_eq (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : m < Ly - 1) {b : ZMod Ly} (hb : b = 0 ∨ m + 1 ≤ b.val)
    (hb1 : b + 1 = 0 ∨ m + 1 ≤ (b + 1).val) : pauliZProd ((plaquetteCorners ((m : ZMod Lx), b) ∩
      torusU m).image physIdx) = extZ ((m : ZMod Lx), b + 1) * extZ ((m : ZMod Lx), b) := by
  have hm1v : m + 1 ≤ (((m : ZMod Lx) + 1 : ZMod Lx)).val :=
    Nat.cast_succ (R := ZMod Lx) m ▸ (ZMod.val_natCast_of_lt (by omega : m + 1 < Lx)).ge
  rw [plaquetteCorners_eq, Finset.insert_inter_of_mem (mem_torusU_left hLxLy hm1 (by omega) _),
    Finset.insert_inter_of_notMem (notMem_torusU_of_coord hLxLy (by omega) (Or.inr hm1v) hb),
    Finset.insert_inter_of_mem (mem_torusU_left hLxLy hm1 (by omega) _),
    Finset.singleton_inter_of_notMem (notMem_torusU_of_coord hLxLy (by omega) (Or.inr hm1v) hb1),
    Finset.insert_empty, Finset.pair_comm, Finset.image_insert, Finset.image_singleton]
  exact pauliZProd_pair_phys' fun h ↦
    zmod_one_ne (by omega : 2 ≤ Ly) (by linear_combination (Prod.ext_iff.mp h).2)
private lemma inter_horiz_eq (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : m < Ly - 1) {a : ZMod Lx} (ha : a = 0 ∨ m + 1 ≤ a.val)
    (ha1 : a + 1 = 0 ∨ m + 1 ≤ (a + 1).val) : pauliZProd ((plaquetteCorners (a, (m : ZMod Ly)) ∩
      torusU m).image physIdx) = extZ (a + 1, (m : ZMod Ly)) * extZ (a, (m : ZMod Ly)) := by
  have hm1v : m + 1 ≤ (((m : ZMod Ly) + 1 : ZMod Ly)).val :=
    Nat.cast_succ (R := ZMod Ly) m ▸ (ZMod.val_natCast_of_lt (by omega : m + 1 < Ly)).ge
  rw [plaquetteCorners_eq, Finset.insert_inter_of_mem (mem_torusU_right hLxLy hm1 (by omega) _),
    Finset.insert_inter_of_mem (mem_torusU_right hLxLy hm1 (by omega) _),
    Finset.insert_inter_of_notMem (notMem_torusU_of_coord hLxLy (by omega) ha (Or.inr hm1v)),
    Finset.singleton_inter_of_notMem (notMem_torusU_of_coord hLxLy (by omega) ha1 (Or.inr hm1v)),
    Finset.insert_empty, Finset.pair_comm, Finset.image_insert, Finset.image_singleton]
  exact pauliZProd_pair_phys' fun h ↦
    zmod_one_ne (by omega : 2 ≤ Lx) (by linear_combination (Prod.ext_iff.mp h).1)

end LocalHelpers

section OperatorDefinitions

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

/-- Step-1 (`m = 1`) tears plus the two red boundary plaquette terms
(`eqn:u1_defect_motion_result`, L2999). -/
noncomputable def torusStep1TearsAndPlaqs (g : ℝ) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  torusTearHam 1 g + (g : ℂ) • (extZ (1, 0) * extZ (1, -1) * ancZ ⟨(0, 0), Or.inl rfl⟩ *
  ancZ ⟨(0, -1), Or.inl rfl⟩) + (g : ℂ) • (extZ (0, 1) * extZ (-1, 1) * ancZ ⟨(0, 0), Or.inl rfl⟩ *
  ancZ ⟨(-1, 0), Or.inr rfl⟩)
lemma torusStep1TearsAndPlaqs_def (g : ℝ) : torusStep1TearsAndPlaqs (Lx := Lx) (Ly := Ly) g =
    torusTearHam 1 g + (g : ℂ) • (extZ (1, 0) * extZ (1, -1) * ancZ ⟨(0, 0), Or.inl rfl⟩ *
    ancZ ⟨(0, -1), Or.inl rfl⟩) + (g : ℂ) • (extZ (0, 1) * extZ (-1, 1) * ancZ ⟨(0, 0), Or.inl
    rfl⟩ * ancZ ⟨(-1, 0), Or.inr rfl⟩) := by rfl
lemma torusStep1TearsAndPlaqs_eq (hLy : 3 ≤ Ly) (g : ℝ) :
    torusStep1TearsAndPlaqs (Lx := Lx) (Ly := Ly) g = ((g⁻¹ : ℂ) • (ancX ⟨(1, 0), Or.inr rfl⟩ *
      extX (1, 0)) + (g : ℂ) • (extZ (1, 0) * extZ (1, -1) * ancZ ⟨(0, 0), Or.inl rfl⟩ *
      ancZ ⟨(0, -1), Or.inl rfl⟩)) + ((g⁻¹ : ℂ) • (ancX ⟨(0, 1), Or.inl rfl⟩ * extX (0, 1)) +
      (g : ℂ) • (extZ (0, 1) * extZ (-1, 1) * ancZ ⟨(0, 0), Or.inl rfl⟩ *
      ancZ ⟨(-1, 0), Or.inr rfl⟩)) := by
  rw [torusStep1TearsAndPlaqs_def, torusTearHam_one hLy]; abel

/-- Outer defect corner `(0, 0)` and intersections `(m + 1, 0)` and `(0, m + 1)`
(`1 ≤ m < Ly - 1`). -/
noncomputable def torusOuterDefectHam (m : ℕ) (g : ℝ) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  ((g⁻¹ : ℂ) • (ancX ⟨(0, 0), Or.inl rfl⟩ * extZ (0, 0)) + (g : ℂ) • extX (0, 0)) + ((g⁻¹ : ℂ) •
  (ancX ⟨(((m + 1 : ℕ) : ZMod Lx), 0), Or.inr rfl⟩ * extZ (((m + 1 : ℕ) : ZMod Lx), 0) * extZ
  (((m + 2 : ℕ) : ZMod Lx), 0)) + (g : ℂ) • (extX (((m + 1 : ℕ) : ZMod Lx), 0) * extZ ((m :
  ZMod Lx), 0) * extZ ((m : ZMod Lx), -1))) + ((g⁻¹ : ℂ) • (ancX ⟨(0, ((m + 1 : ℕ) : ZMod Ly)),
  Or.inl rfl⟩ * extZ (0, ((m + 1 : ℕ) : ZMod Ly)) * extZ (0, ((m + 2 : ℕ) : ZMod Ly))) + (g : ℂ) •
  (extX (0, ((m + 1 : ℕ) : ZMod Ly)) * extZ (0, (m : ZMod Ly)) * extZ (-1, (m : ZMod Ly))))
lemma torusOuterDefectHam_def (m : ℕ) (g : ℝ) : torusOuterDefectHam (Lx := Lx) (Ly := Ly) m g =
    ((g⁻¹ : ℂ) • (ancX ⟨(0, 0), Or.inl rfl⟩ * extZ (0, 0)) + (g : ℂ) • extX (0, 0)) + ((g⁻¹ : ℂ) •
    (ancX ⟨(((m + 1 : ℕ) : ZMod Lx), 0), Or.inr rfl⟩ * extZ (((m + 1 : ℕ) : ZMod Lx), 0) * extZ
    (((m + 2 : ℕ) : ZMod Lx), 0)) + (g : ℂ) • (extX (((m + 1 : ℕ) : ZMod Lx), 0) * extZ ((m :
    ZMod Lx), 0) * extZ ((m : ZMod Lx), -1))) + ((g⁻¹ : ℂ) • (ancX ⟨(0, ((m + 1 : ℕ) : ZMod Ly)),
    Or.inl rfl⟩ * extZ (0, ((m + 1 : ℕ) : ZMod Ly)) * extZ (0, ((m + 2 : ℕ) : ZMod Ly))) +
    (g : ℂ) • (extX (0, ((m + 1 : ℕ) : ZMod Ly)) * extZ (0, (m : ZMod Ly)) *
    extZ (-1, (m : ZMod Ly)))) := by rfl

/-- Untouched outer-defect edges along $L_0$ beyond layer $L_{m+1}$ (`k ≥ m + 2`). -/
noncomputable def torusUntouchedL0Ham (m : ℕ) (g : ℝ) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  (∑ k ∈ Finset.Ico (m + 2) Lx, ((g⁻¹ : ℂ) • (ancX ⟨((k : ZMod Lx), 0), Or.inr rfl⟩ * extZ
  ((k : ZMod Lx), 0) * extZ (((k + 1 : ℕ) : ZMod Lx), 0)) + (g : ℂ) • extX ((k : ZMod Lx), 0))) +
  (∑ k ∈ Finset.Ico (m + 2) Ly, ((g⁻¹ : ℂ) • (ancX ⟨(0, (k : ZMod Ly)), Or.inl rfl⟩ * extZ (0,
  (k : ZMod Ly)) * extZ (0, ((k + 1 : ℕ) : ZMod Ly))) + (g : ℂ) • extX (0, (k : ZMod Ly))))
lemma torusUntouchedL0Ham_def (m : ℕ) (g : ℝ) : torusUntouchedL0Ham (Lx := Lx) (Ly := Ly) m g =
    (∑ k ∈ Finset.Ico (m + 2) Lx, ((g⁻¹ : ℂ) • (ancX ⟨((k : ZMod Lx), 0), Or.inr rfl⟩ * extZ
    ((k : ZMod Lx), 0) * extZ (((k + 1 : ℕ) : ZMod Lx), 0)) + (g : ℂ) • extX ((k : ZMod Lx), 0)))
    + (∑ k ∈ Finset.Ico (m + 2) Ly, ((g⁻¹ : ℂ) • (ancX ⟨(0, (k : ZMod Ly)), Or.inl rfl⟩ * extZ
    (0, (k : ZMod Ly)) * extZ (0, ((k + 1 : ℕ) : ZMod Ly))) + (g : ℂ) • extX (0,
    (k : ZMod Ly)))) := by rfl

/-- Duality-transformed interior (`torusU m \ torusL0`) together with boundary $Z$-dual terms
at `(1, 0)`, `(0, 1)`, and `2 ≤ k ≤ m`. -/
noncomputable def torusDualInteriorHam (m : ℕ) (g : ℝ) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  (∑ q ∈ torusU m \ torusL0, ((g⁻¹ : ℂ) • extX q + (g : ℂ) • (moveSeqExtXTarget m q *
  pauliZProd ((startCzAncNb q).image ancIdx)))) + (g : ℂ) • (extZ (1, 0) * extZ (1, -1) *
  ancZ ⟨(0, 0), Or.inl rfl⟩ * ancZ ⟨(0, -1), Or.inl rfl⟩) + (g : ℂ) • (extZ (0, 1) * extZ (-1, 1)
  * ancZ ⟨(0, 0), Or.inl rfl⟩ * ancZ ⟨(-1, 0), Or.inr rfl⟩) + (∑ k ∈ Finset.Icc 2 m, ((g : ℂ) •
  extBarePlaquette (((k - 1 : ℕ) : ZMod Lx), -1) + (g : ℂ) • extBarePlaquette (-1, ((k - 1 : ℕ) :
  ZMod Ly))))
lemma torusDualInteriorHam_def (m : ℕ) (g : ℝ) : torusDualInteriorHam (Lx := Lx) (Ly := Ly) m g =
    (∑ q ∈ torusU m \ torusL0, ((g⁻¹ : ℂ) • extX q + (g : ℂ) • (moveSeqExtXTarget m q *
    pauliZProd ((startCzAncNb q).image ancIdx)))) + (g : ℂ) • (extZ (1, 0) * extZ (1, -1) *
    ancZ ⟨(0, 0), Or.inl rfl⟩ * ancZ ⟨(0, -1), Or.inl rfl⟩) + (g : ℂ) • (extZ (0, 1) * extZ
    (-1, 1) * ancZ ⟨(0, 0), Or.inl rfl⟩ * ancZ ⟨(-1, 0), Or.inr rfl⟩) + (∑ k ∈ Finset.Icc 2 m,
    ((g : ℂ) • extBarePlaquette (((k - 1 : ℕ) : ZMod Lx), -1) + (g : ℂ) • extBarePlaquette (-1,
    ((k - 1 : ℕ) : ZMod Ly)))) := by rfl

/-- Inner defect Hamiltonian along `torusLayer (m + 1) \ torusL0`. -/
noncomputable def torusInnerDefectHam (m : ℕ) (g : ℝ) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  ∑ q ∈ torusLayer (m + 1) \ torusL0, ((g⁻¹ : ℂ) • extBarePlaquette q +
    (g : ℂ) • (extX q * pauliZProd ((plaquetteCorners (q - (1, 1)) ∩ torusU m).image physIdx)))
lemma torusInnerDefectHam_def (m : ℕ) (g : ℝ) : torusInnerDefectHam (Lx := Lx) (Ly := Ly) m g =
    ∑ q ∈ torusLayer (m + 1) \ torusL0, ((g⁻¹ : ℂ) • extBarePlaquette q + (g : ℂ) • (extX q *
      pauliZProd ((plaquetteCorners (q - (1, 1)) ∩ torusU m).image physIdx))) := by rfl

/-- Untouched bulk layers `L_l \ L_0` for `m + 2 ≤ l < Ly`. -/
noncomputable def torusBulkUntouchedHam (m : ℕ) (g : ℝ) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  ∑ l ∈ Finset.Ico (m + 2) Ly, ∑ q ∈ torusLayer l \ torusL0,
    ((g⁻¹ : ℂ) • extPlaquette q + (g : ℂ) • extX q)
lemma torusBulkUntouchedHam_def (m : ℕ) (g : ℝ) : torusBulkUntouchedHam (Lx := Lx) (Ly := Ly) m g =
    ∑ l ∈ Finset.Ico (m + 2) Ly, ∑ q ∈ torusLayer l \ torusL0,
      ((g⁻¹ : ℂ) • extPlaquette q + (g : ℂ) • extX q) := by rfl

end OperatorDefinitions

section GeneralStepMotion

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

/-- Combined action of `uMoveSeq m * uStartTorus` on `extX q` for `0 ≤ m ≤ Ly - 1`. -/
theorem conjStarAlgAut_uMoveSeq_uStartTorus_extX (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    {m : ℕ} (hm : m ≤ Ly - 1) (q : TorusSite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uMoveSeq m * uStartTorus) (extX q) =
      moveSeqExtXTarget m q * pauliZProd ((startCzAncNb q).image ancIdx) := by
  rw [conjStarAlgAut_mul_apply, conjStarAlgAut_uStartTorus_extX (by omega) hLy q, map_mul,
    conjStarAlgAut_uMoveSeq_extX hLy hLxLy hm q,
    conjStarAlgAut_uMoveSeq_ancPauliZProd hLxLy hm (startCzAncNb q)]

private noncomputable def stepTerm (m : ℕ) (g : ℝ) (q : TorusSite Lx Ly) :
    extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly := (g⁻¹ : ℂ) • moveSeqExtPlaqTarget m q +
  (g : ℂ) • (moveSeqExtXTarget m q * pauliZProd ((startCzAncNb q).image ancIdx))
private lemma conjStarAlgAut_uMoveSeq_sum_eq (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) {m : ℕ}
    (hm : m ≤ Ly - 1) (g : ℝ) : Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uMoveSeq m * uStartTorus) (extXuMooreHam g) = ∑ q : TorusSite Lx Ly, stepTerm m g q := by
  rw [extXuMooreHam_def, map_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_add, map_smul, map_smul, conjStarAlgAut_uMoveSeq_uStartTorus_extPlaquette hLy hLxLy hm q,
    conjStarAlgAut_uMoveSeq_uStartTorus_extX hLy hLxLy hm q, stepTerm]
private lemma sum_torusU_stepTerm_parts (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : m ≤ Ly - 1) (g : ℝ) :
    stepTerm (Lx := Lx) (Ly := Ly) m g (1, 0) + stepTerm m g (0, 1) +
      (∑ k ∈ Finset.Icc 2 m, stepTerm m g ((k : ZMod Lx), 0)) +
      (∑ k ∈ Finset.Icc 2 m, stepTerm m g (0, (k : ZMod Ly))) +
      ∑ q ∈ torusU m \ torusL0, stepTerm m g q = torusTearHam m g + torusDualInteriorHam m g := by
  rw [torusTearHam_def, ite_eq_right_iff.mpr (by omega), add_zero, show min m (Ly - 1) = m by
    omega, sum_Icc_succ_bot hm1, torusDualInteriorHam_def]
  simp only [Nat.cast_one, show (1 + 1 : ℕ) = 2 from rfl, Finset.sum_add_distrib]
  rw [show ∀ t1 t2 sx sy su1 su2 p1 p2 qx qy : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly,
      (t1 + t2 + (sx + sy)) + (su1 + su2 + p1 + p2 + (qx + qy)) =
      (t1 + p1) + (t2 + p2) + (sx + qx) + (sy + qy) + (su1 + su2) from fun _ _ _ _ _ _ _ _ _ _ ↦
      by abel, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_)
    ?_
  · rw [stepTerm, movePlaq_x0 (zmod_one_ne (by omega)), ite_eq_left_iff.mpr (absurd
      ((ZMod.val_one'' (n := Lx) (by omega)).symm ▸ hm1)), dual_1y_prod hLy hLxLy
      (zmod_one_ne (by omega)).symm (Nat.cast_one (R := ZMod Lx) ▸ mem_torusU_x0 hLxLy (by omega)
      le_rfl hm1), zero_sub]
  · rw [stepTerm, movePlaq_0y (zmod_one_ne (by omega)), ite_eq_left_iff.mpr (absurd
      ((ZMod.val_one'' (n := Ly) (by omega)).symm ▸ hm1)), dual_x1_prod hLy hLxLy
      (zmod_one_ne (by omega)).symm (Nat.cast_one (R := ZMod Ly) ▸ mem_torusU_0y hLxLy (by omega)
      le_rfl hm1), zero_sub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_; rcases Finset.mem_Icc.mp hk with ⟨hk2, hkm⟩
    have hk0 := zmod_natCast_ne_zero (n := Lx) (k := k) (by omega) (by omega)
    rw [stepTerm, movePlaq_x0 hk0, ite_eq_left_iff.mpr (absurd ((ZMod.val_natCast_of_lt (n := Lx)
      (a := k) (by omega)).symm ▸ hkm)), moveX_mem (mem_torusU_x0 hLxLy (by omega) (by omega) hkm),
      startCzAncNb_x0 (by omega) hLy hk0 (zmod_natCast_ne_one hk2 (by omega)), Finset.image_empty,
      Finset.sdiff_empty, Finset.image_empty, pauliZProd_empty, mul_one,
      show ((k : ZMod Lx), (0 : ZMod Ly)) - (1, 1) = (((k - 1 : ℕ) : ZMod Lx), -1) from
        Prod.ext (by simp [Nat.cast_sub (by omega : 1 ≤ k)]) (zero_sub 1),
      extBarePlaquette_eq_pauliZProd]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_; rcases Finset.mem_Icc.mp hk with ⟨hk2, hkm⟩
    have hk0 := zmod_natCast_ne_zero (n := Ly) (k := k) (by omega) (by omega)
    rw [stepTerm, movePlaq_0y hk0, ite_eq_left_iff.mpr (absurd ((ZMod.val_natCast_of_lt (n := Ly)
      (a := k) (by omega)).symm ▸ hkm)), moveX_mem (mem_torusU_0y hLxLy (by omega) (by omega) hkm),
      startCzAncNb_0y (by omega) hLy hk0 (zmod_natCast_ne_one hk2 (by omega)), Finset.image_empty,
      Finset.sdiff_empty, Finset.image_empty, pauliZProd_empty, mul_one,
      show ((0 : ZMod Lx), (k : ZMod Ly)) - (1, 1) = (-1, ((k - 1 : ℕ) : ZMod Ly)) from
        Prod.ext (zero_sub 1) (by simp [Nat.cast_sub (by omega : 1 ≤ k)]),
      extBarePlaquette_eq_pauliZProd]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_sdiff, mem_torusL0, not_or] at hq; rw [stepTerm, moveSeqExtPlaqTarget_def]
    simp [show q ≠ (0, 0) by simp [Prod.ext_iff, hq.2.1], hq.2.2, hq.2.1, hq.1]
private lemma startCzAncNb_empty_of_min_ge_two {q : TorusSite Lx Ly} (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (hmin : 2 ≤ min q.1.val q.2.val) : startCzAncNb (Lx := Lx) (Ly := Ly) q = ∅ :=
  startCzAncNb_bulk (fun h ↦ by rw [h, ZMod.val_zero] at hmin; omega) (fun h ↦ by
    rw [h, ZMod.val_one'' (by omega)] at hmin; omega) (fun h ↦ by
    rw [h, ZMod.val_zero] at hmin; omega) (fun h ↦ by
    rw [h, ZMod.val_one'' (by omega)] at hmin; omega)
private lemma moveSeqExtXTarget_disjoint_ancEmpty {m : ℕ} {q : TorusSite Lx Ly}
    (hqU : q ∉ torusU m) (hanc : startCzAncNb q = ∅) (hinter : plaquetteCorners (q - (1, 1)) ∩
      torusU m = ∅) : moveSeqExtXTarget (Lx := Lx) (Ly := Ly) m q * pauliZProd ((startCzAncNb
      q).image ancIdx) = extX q := by
  rw [moveX_notMem hqU, hanc, hinter, Finset.image_empty, Finset.image_empty, pauliZProd_empty,
    mul_one, mul_one]

/-- General step-`m` (`1 ≤ m < Ly - 1`) defect-motion Hamiltonian decomposition (`eq:H_bulk`
L2593, L2623–2628). For the wrapped pre-final step `m = Ly - 1`, see
`conjStarAlgAut_uMoveSeq_top_uStart_extXuMooreHam`. -/
theorem conjStarAlgAut_uMoveSeq_uStart_extXuMooreHam (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    {m : ℕ} (hm1 : 1 ≤ m) (hm : m < Ly - 1) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uMoveSeq m * uStartTorus) (extXuMooreHam g) =
      torusTearHam m g + torusOuterDefectHam m g + torusUntouchedL0Ham m g +
        torusDualInteriorHam m g + torusInnerDefectHam m g + torusBulkUntouchedHam m g := by
  have hLx : 3 ≤ Lx := by omega
  have hi {x : ℕ} (hx : x ∈ Finset.Icc 1 m) : x ∈ Set.Ico 1 Ly :=
    ⟨(Finset.mem_Icc.mp hx).1, by have := (Finset.mem_Icc.mp hx).2; omega⟩
  rw [conjStarAlgAut_uMoveSeq_sum_eq hLy hLxLy hm.le g, ← torusL0_union_biUnion_torusLayer hLxLy,
    Finset.sum_union (by rw [Finset.disjoint_biUnion_right]; exact fun k _ ↦
      disjoint_torusL0_torusLayer_sdiff k), Finset.sum_biUnion (fun _ hx _ hy ↦
      pairwiseDisjoint_torusLayer_sdiff (Finset.mem_Ico.mp hx) (Finset.mem_Ico.mp hy)),
    torusL0_sum_split (by omega) hLxLy, sum_Ico_split (by omega : 2 ≤ m + 1) (by omega :
      m + 1 < Lx), Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), sum_Ico_split (by omega :
      2 ≤ m + 1) (by omega : m + 1 < Ly), Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1),
    sum_Ico_split hm1 (by omega : m < Ly), Finset.sum_eq_sum_Ico_succ_bot (by omega : m + 1 < Ly),
    ← Finset.sum_biUnion (fun _ hx _ hy ↦ pairwiseDisjoint_torusLayer_sdiff (hi hx) (hi hy)),
    ← torusU_sdiff_torusL0_eq_biUnion, show m + 1 + 1 = m + 2 from rfl, show ∀ a0 a1 b1 ix1 m1x
      ix2 iy1 m1y iy2 u i bk : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly, (a0 + a1 + b1 + ((ix1 + m1x) +
      ix2) + ((iy1 + m1y) + iy2)) + (u + (i + bk)) = (a1 + b1 + ix1 + iy1 + u) + (a0 + m1x + m1y)
      + (ix2 + iy2) + i + bk from fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by abel, show torusTearHam m g +
      torusOuterDefectHam m g + torusUntouchedL0Ham m g + torusDualInteriorHam m g +
      torusInnerDefectHam m g + torusBulkUntouchedHam m g = (torusTearHam m g +
      torusDualInteriorHam m g) + torusOuterDefectHam m g + torusUntouchedL0Ham m g +
      torusInnerDefectHam m g + torusBulkUntouchedHam m g by abel]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (sum_torusU_stepTerm_parts hLy hLxLy hm1 hm.le g) ?_) ?_) ?_) ?_
  · rw [torusOuterDefectHam_def]; refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · rw [stepTerm, moveSeqExtPlaqTarget_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        moveSeqExtXTarget_disjoint_ancEmpty (notMem_torusU_of_coord hLxLy (by omega) (Or.inl rfl)
        (Or.inl rfl)) (startCzAncNb_00 hLx hLy) (plaquetteCorners_disjoint_torusU hLy hLxLy hm
        (Or.inl rfl) (Or.inl rfl))]
    · have hk0 := zmod_natCast_ne_zero (n := Lx) (by omega) (by omega : m + 1 < Lx)
      rw [stepTerm, movePlaq_x0 hk0, ite_eq_right_iff.mpr (fun h ↦ absurd ((ZMod.val_natCast_of_lt
        (by omega : m + 1 < Lx)) ▸ h) (by omega)), ← Nat.cast_succ, moveX_notMem
        (notMem_torusU_x0 (m + 1) hLxLy (by omega) le_rfl (by omega)), startCzAncNb_x0 hLx hLy hk0
        (zmod_natCast_ne_one (by omega) (by omega)), Finset.image_empty, pauliZProd_empty, mul_one,
        show (((m + 1 : ℕ) : ZMod Lx), (0 : ZMod Ly)) - (1, 1) = ((m : ZMod Lx), -1) from Prod.ext
        (by simp [Nat.cast_add]) (zero_sub 1), inter_vert_eq hLy hLxLy hm1 hm (Or.inr
        ((zmod_neg_one_val' (n := Ly) (by omega)).symm ▸ (by omega : m + 1 ≤ Ly - 1)))
        (Or.inl (neg_add_cancel 1)), neg_add_cancel, ← mul_assoc]
    · have hk0 := zmod_natCast_ne_zero (n := Ly) (by omega) (by omega : m + 1 < Ly)
      rw [stepTerm, movePlaq_0y hk0, ite_eq_right_iff.mpr (fun h ↦ absurd ((ZMod.val_natCast_of_lt
        (by omega : m + 1 < Ly)) ▸ h) (by omega)), ← Nat.cast_succ, moveX_notMem
        (notMem_torusU_0y (m + 1) hLxLy (by omega) le_rfl (by omega)), startCzAncNb_0y hLx hLy hk0
        (zmod_natCast_ne_one (by omega) (by omega)), Finset.image_empty, pauliZProd_empty, mul_one,
        show ((0 : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly)) - (1, 1) = (-1, (m : ZMod Ly)) from Prod.ext
        (zero_sub 1) (by simp [Nat.cast_add]), inter_horiz_eq hLy hLxLy hm1 hm (Or.inr
        ((zmod_neg_one_val' (n := Lx) (by omega)).symm ▸ (by omega : m + 1 ≤ Lx - 1)))
        (Or.inl (neg_add_cancel 1)), neg_add_cancel, ← mul_assoc]
  · rw [torusUntouchedL0Ham_def]; refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k hk ↦ ?_) (Finset.sum_congr rfl fun k hk ↦ ?_)
    · rw [Finset.mem_Ico] at hk; have hk0 := zmod_natCast_ne_zero (n := Lx) (by omega) hk.2
      rw [stepTerm, movePlaq_x0 hk0, ite_eq_right_iff.mpr (fun h ↦ absurd ((ZMod.val_natCast_of_lt
        hk.2) ▸ h) (by omega)), ← Nat.cast_succ, moveSeqExtXTarget_disjoint_ancEmpty
        (notMem_torusU_x0 k hLxLy (by omega) (by omega) hk.2.le) (startCzAncNb_x0 hLx hLy hk0
        (zmod_natCast_ne_one (by omega) hk.2)) (plaquetteCorners_disjoint_torusU hLy hLxLy hm
        (Or.inr ((ZMod.val_natCast_of_lt hk.2).symm ▸ hk.1)) (Or.inl rfl))]
    · rw [Finset.mem_Ico] at hk; have hk0 := zmod_natCast_ne_zero (n := Ly) (by omega) hk.2
      rw [stepTerm, movePlaq_0y hk0, ite_eq_right_iff.mpr (fun h ↦ absurd ((ZMod.val_natCast_of_lt
        hk.2) ▸ h) (by omega)), ← Nat.cast_succ, moveSeqExtXTarget_disjoint_ancEmpty
        (notMem_torusU_0y k hLxLy (by omega) (by omega) hk.2.le) (startCzAncNb_0y hLx hLy hk0
        (zmod_natCast_ne_one (by omega) hk.2)) (plaquetteCorners_disjoint_torusU hLy hLxLy hm
        (Or.inl rfl) (Or.inr ((ZMod.val_natCast_of_lt hk.2).symm ▸ hk.1)))]
  · rw [torusInnerDefectHam_def]; refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq' := hq; rw [Finset.mem_sdiff, mem_torusL0, not_or] at hq
    have hU := Finset.disjoint_right.mp (disjoint_torusU_torusLayer hLxLy hm) hq.1
    have hmin := (mem_torusLayer_sdiff_torusL0 (by omega) (by omega : m + 1 < Ly) q).mp hq'
    rw [stepTerm, movePlaq_bulk_notMem hq.2.1 hq.2.2 hU, moveX_notMem hU,
      startCzAncNb_empty_of_min_ge_two hLx hLy (by omega), Finset.image_empty, pauliZProd_empty,
      mul_one]
  · rw [torusBulkUntouchedHam_def]; refine Finset.sum_congr rfl fun l hl ↦
      Finset.sum_congr rfl fun q hq ↦ ?_; have hl' := Finset.mem_Ico.mp hl
    have hmin := (mem_torusLayer_sdiff_torusL0 (by omega : 1 ≤ l) hl'.2 q).mp hq
    rw [Finset.mem_sdiff, mem_torusL0, not_or] at hq
    have hU : q ∉ torusU m := notMem_torusU_of_coord hLxLy (by omega : m < Ly)
      (Or.inr (by omega)) (Or.inr (by omega))
    rw [stepTerm, movePlaq_bulk_notMem hq.2.1 hq.2.2 hU, ← extPlaquette_of_notMem (not_or.mpr
      hq.2), moveSeqExtXTarget_disjoint_ancEmpty hU (startCzAncNb_empty_of_min_ge_two hLx hLy
      (by omega)) (plaquetteCorners_disjoint_torusU hLy hLxLy hm (Or.inr (by omega))
      (Or.inr (by omega)))]

/-- Wrapped pre-final step `m = Ly - 1` (just before `uFinalTorus`): `Finset.univ \ torusU (Ly - 1)`
equals `torusLayer Ly`, whose sites `(0, 0)` and `(k, 0)` (`Ly ≤ k < Lx`) remain outside
`torusU (Ly - 1)`. -/
theorem conjStarAlgAut_uMoveSeq_top_uStart_extXuMooreHam (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uMoveSeq (Ly - 1) * uStartTorus) (extXuMooreHam g) =
      torusTearHam (Ly - 1) g + torusDualInteriorHam (Ly - 1) g +
        ∑ q ∈ torusLayer Ly, ((g⁻¹ : ℂ) • moveSeqExtPlaqTarget (Ly - 1) q + (g : ℂ) •
          (moveSeqExtXTarget (Ly - 1) q * pauliZProd ((startCzAncNb q).image ancIdx))) := by
  have hu : torusU (Lx := Lx) (Ly := Ly) (Ly - 1) = (torusL0 ∩ torusU (Ly - 1)) ∪
      (torusU (Ly - 1) \ torusL0) := by
    ext q; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  rw [conjStarAlgAut_uMoveSeq_sum_eq hLy hLxLy le_rfl g, ← Finset.sum_sdiff (Finset.subset_univ _),
    torusU_compl_eq_torusLayer (by omega) hLxLy, hu, Finset.sum_union
    (disjoint_sdiff_self_right.mono_left Finset.inter_subset_left), ← Finset.sum_ite_mem,
    torusL0_sum_split (by omega) hLxLy, sum_Ico_split (by omega : 2 ≤ Ly - 1) (by omega :
      Ly - 1 < Lx), show Ly - 1 + 1 = Ly by omega, show Finset.Ico 2 Ly = Finset.Icc 2 (Ly - 1) by
      ext; simp; omega, Finset.sum_eq_zero (fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h
      (notMem_torusU_x0 k hLxLy (by omega) (by have := (Finset.mem_Ico.mp hk).1; omega)
      (Finset.mem_Ico.mp hk).2.le)), ite_eq_right_iff.mpr (fun h ↦ absurd h
      (notMem_torusU_of_coord hLxLy (by omega) (Or.inl rfl) (Or.inl rfl))), ite_eq_left_iff.mpr
      (absurd (Nat.cast_one (R := ZMod Lx) ▸ mem_torusU_x0 hLxLy (by omega) le_rfl (by omega))),
    ite_eq_left_iff.mpr (absurd (Nat.cast_one (R := ZMod Ly) ▸ mem_torusU_0y hLxLy (by omega)
      le_rfl (by omega))), Finset.sum_congr rfl (fun k hk ↦ ite_eq_left_iff.mpr (absurd
      (mem_torusU_x0 hLxLy (by omega) (by have := (Finset.mem_Icc.mp hk).1; omega)
      (Finset.mem_Icc.mp hk).2))), Finset.sum_congr rfl (fun k hk ↦ ite_eq_left_iff.mpr (absurd
      (mem_torusU_0y hLxLy (by omega) (by have := (Finset.mem_Icc.mp hk).1; omega)
      (Finset.mem_Icc.mp hk).2))), zero_add, add_zero, show ∀ bk a1 a2 ix1 iy1 u : extSpace Lx Ly
      →ₗ[ℂ] extSpace Lx Ly, bk + (a1 + a2 + ix1 + iy1 + u) = (a1 + a2 + ix1 + iy1 + u) + bk from
      fun _ _ _ _ _ _ ↦ by abel, sum_torusU_stepTerm_parts hLy hLxLy (by omega) le_rfl]; rfl

end GeneralStepMotion

section Step1AndFullBulkSweep

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

private lemma step1_dual_11 (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    moveSeqExtXTarget (Lx := Lx) (Ly := Ly) 1 (1, 1) * pauliZProd ((startCzAncNb (1, 1)).image
      ancIdx) = extZ (1, 1) * ancZ ⟨(0, 0), Or.inl rfl⟩ * ancZ ⟨(1, 0), Or.inr rfl⟩ *
      ancZ ⟨(0, 1), Or.inl rfl⟩ := by
  have hx1 := zmod_one_ne (n := Lx) (by omega); have hy1 := zmod_one_ne (n := Ly) (by omega)
  rw [moveX_mem (mem_torusU_1 hLy hLxLy (Or.inl rfl)), (Prod.ext (sub_self 1) (sub_self 1) :
    ((1 : ZMod Lx), (1 : ZMod Ly)) - (1, 1) = (0, 0)), plaquetteCorners_eq,
    startCzAncNb_11 (by omega) hLy]
  simp only [zero_add, Finset.image_insert, Finset.image_singleton]
  rw [Finset.insert_sdiff_of_mem _ (by simp), Finset.insert_sdiff_of_mem _ (by simp),
    Finset.insert_sdiff_of_mem _ (by simp), Finset.sdiff_eq_self_iff_disjoint.mpr
      (by simp [hx1, hy1]), Finset.image_singleton, pauliZProd_singleton, ← extZ_def,
    pauliZProd_triple (by simp [hx1.symm]) (by simp [hy1.symm]) (by simp [hx1]), ← ancZ_def,
    ← ancZ_def, ← ancZ_def, ← mul_assoc, ← mul_assoc]
private lemma step1_inner_22 (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    pauliZProd ((plaquetteCorners (((2 : ZMod Lx), (2 : ZMod Ly)) - (1, 1)) ∩ torusU 1).image
      physIdx) = extZ (2, 1) * extZ (1, 2) * extZ (1, 1) := by
  have hx1 := zmod_one_ne (n := Lx) (by omega); have hy1 := zmod_one_ne (n := Ly) (by omega)
  have h22 : ((2 : ZMod Lx), (2 : ZMod Ly)) ∉ torusU 1 := notMem_torusU_of_coord hLxLy (by omega)
    (Or.inr (ZMod.val_natCast_of_lt (by omega)).ge) (Or.inr (ZMod.val_natCast_of_lt hLy).ge)
  rw [(Prod.ext (by simp; ring) (by simp; ring) : ((2 : ZMod Lx), (2 : ZMod Ly)) - (1, 1) =
    (1, 1)), plaquetteCorners_eq]; simp only [one_add_one_eq_two]
  rw [Finset.insert_inter_of_mem (mem_torusU_1 hLy hLxLy (Or.inl rfl)),
    Finset.insert_inter_of_mem (mem_torusU_1 hLy hLxLy (Or.inr rfl)),
    Finset.insert_inter_of_mem (mem_torusU_1 hLy hLxLy (Or.inl rfl)),
    Finset.singleton_inter_of_notMem h22, Finset.insert_empty, Finset.insert_comm (1, 1) (2, 1),
    Finset.pair_comm (1, 1) (1, 2), Finset.image_insert, Finset.image_insert,
    Finset.image_singleton, pauliZProd_triple (physIdx_inj.ne.mpr fun h ↦ hx1
      (by linear_combination (Prod.ext_iff.mp h).1)) (physIdx_inj.ne.mpr fun h ↦ hx1
      (by linear_combination (Prod.ext_iff.mp h).1)) (physIdx_inj.ne.mpr fun h ↦ hy1
      (by linear_combination (Prod.ext_iff.mp h).2)), ← extZ_def, ← extZ_def, ← extZ_def]

/-- Step-1 (`m = 1`) defect-motion Hamiltonian decomposition (`eqn:u1_defect_motion_result`,
L2997–3008), with the swapped $\hat x/\hat y$ indices in L3003–3004 repaired. -/
theorem conjStarAlgAut_uMoveSeq1_uStart_extXuMooreHam (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (uMoveSeq 1 * uStartTorus)
      (extXuMooreHam g) = torusStep1TearsAndPlaqs g + ((g⁻¹ : ℂ) • (ancX ⟨(0, 0), Or.inl rfl⟩ *
      extZ (0, 0)) + (g : ℂ) • extX (0, 0)) + (((g⁻¹ : ℂ) • (ancX ⟨(2, 0), Or.inr rfl⟩ *
      extZ (2, 0) * extZ (3, 0)) + (g : ℂ) • (extX (2, 0) * extZ (1, 0) * extZ (1, -1))) +
      ((g⁻¹ : ℂ) • (ancX ⟨(0, 2), Or.inl rfl⟩ * extZ (0, 2) * extZ (0, 3)) + (g : ℂ) •
      (extX (0, 2) * extZ (0, 1) * extZ (-1, 1)))) + ((∑ k ∈ Finset.Ico 3 Lx, ((g⁻¹ : ℂ) •
      (ancX ⟨((k : ZMod Lx), 0), Or.inr rfl⟩ * extZ ((k : ZMod Lx), 0) * extZ (((k + 1 : ℕ) :
      ZMod Lx), 0)) + (g : ℂ) • extX ((k : ZMod Lx), 0))) + (∑ k ∈ Finset.Ico 3 Ly, ((g⁻¹ : ℂ) •
      (ancX ⟨(0, (k : ZMod Ly)), Or.inl rfl⟩ * extZ (0, (k : ZMod Ly)) * extZ (0, ((k + 1 : ℕ) :
      ZMod Ly))) + (g : ℂ) • extX (0, (k : ZMod Ly))))) + (((g⁻¹ : ℂ) • extX (1, 1) + (g : ℂ) •
      (extZ (1, 1) * ancZ ⟨(0, 0), Or.inl rfl⟩ * ancZ ⟨(1, 0), Or.inr rfl⟩ * ancZ ⟨(0, 1),
      Or.inl rfl⟩)) + (∑ k ∈ Finset.Ico 2 Ly, ((g⁻¹ : ℂ) • extX (1, (k : ZMod Ly)) + (g : ℂ) •
      (extZ (1, (k : ZMod Ly)) * extZ (1, (k : ZMod Ly) - 1) * ancZ ⟨(0, (k : ZMod Ly)),
      Or.inl rfl⟩ * ancZ ⟨(0, (k : ZMod Ly) - 1), Or.inl rfl⟩))) + (∑ k ∈ Finset.Ico 2 Lx,
      ((g⁻¹ : ℂ) • extX ((k : ZMod Lx), 1) + (g : ℂ) • (extZ ((k : ZMod Lx), 1) *
      extZ ((k : ZMod Lx) - 1, 1) * ancZ ⟨((k : ZMod Lx), 0), Or.inr rfl⟩ *
      ancZ ⟨((k : ZMod Lx) - 1, 0), Or.inr rfl⟩)))) + (((g⁻¹ : ℂ) • extBarePlaquette (2, 2) +
      (g : ℂ) • (extX (2, 2) * extZ (2, 1) * extZ (1, 2) * extZ (1, 1))) +
      (∑ k ∈ Finset.Ico 3 Ly, ((g⁻¹ : ℂ) • extBarePlaquette (2, (k : ZMod Ly)) + (g : ℂ) •
      (extX (2, (k : ZMod Ly)) * extZ (1, (k : ZMod Ly)) * extZ (1, (k : ZMod Ly) - 1)))) +
      (∑ k ∈ Finset.Ico 3 Lx, ((g⁻¹ : ℂ) • extBarePlaquette ((k : ZMod Lx), 2) + (g : ℂ) •
      (extX ((k : ZMod Lx), 2) * extZ ((k : ZMod Lx), 1) * extZ ((k : ZMod Lx) - 1, 1))))) +
      (∑ l ∈ Finset.Ico 3 Ly, ∑ q ∈ torusLayer l \ torusL0,
        ((g⁻¹ : ℂ) • extPlaquette q + (g : ℂ) • extX q)) := by
  have hy3 : ∀ k ∈ Finset.Ico 3 Ly, extX (2, (k : ZMod Ly)) * pauliZProd ((plaquetteCorners
      (((2 : ZMod Lx), (k : ZMod Ly)) - (1, 1)) ∩ torusU 1).image physIdx) =
      extX (2, (k : ZMod Ly)) * extZ (1, (k : ZMod Ly)) * extZ (1, (k : ZMod Ly) - 1) := by
    intro k hk; rcases Finset.mem_Ico.mp hk with ⟨hk3, hkLy⟩; have hv := ZMod.val_natCast_of_lt hkLy
    rw [(Prod.ext (by simp; ring) rfl : ((2 : ZMod Lx), (k : ZMod Ly)) - (1, 1) =
        (((1 : ℕ) : ZMod Lx), (k : ZMod Ly) - 1)), inter_vert_eq hLy hLxLy le_rfl (by omega)
      (Or.inr (by rw [zmod_sub_one_val' (zmod_natCast_ne_zero (by omega) hkLy), hv]; omega))
      (Or.inr (by rw [sub_add_cancel, hv]; omega)), Nat.cast_one, sub_add_cancel, ← mul_assoc]
  have hx3 : ∀ k ∈ Finset.Ico 3 Lx, extX ((k : ZMod Lx), 2) * pauliZProd ((plaquetteCorners
      (((k : ZMod Lx), (2 : ZMod Ly)) - (1, 1)) ∩ torusU 1).image physIdx) =
      extX ((k : ZMod Lx), 2) * extZ ((k : ZMod Lx), 1) * extZ ((k : ZMod Lx) - 1, 1) := by
    intro k hk; rcases Finset.mem_Ico.mp hk with ⟨hk3, hkLx⟩; have hv := ZMod.val_natCast_of_lt hkLx
    rw [(Prod.ext rfl (by simp; ring) : ((k : ZMod Lx), (2 : ZMod Ly)) - (1, 1) =
        ((k : ZMod Lx) - 1, ((1 : ℕ) : ZMod Ly))), inter_horiz_eq hLy hLxLy le_rfl (by omega)
      (Or.inr (by rw [zmod_sub_one_val' (zmod_natCast_ne_zero (by omega) hkLx), hv]; omega))
      (Or.inr (by rw [sub_add_cancel, hv]; omega)), Nat.cast_one, sub_add_cancel, ← mul_assoc]
  rw [conjStarAlgAut_uMoveSeq_uStart_extXuMooreHam hLy hLxLy le_rfl (by omega) g,
    torusOuterDefectHam_def, torusUntouchedL0Ham_def, torusDualInteriorHam_def,
    torusInnerDefectHam_def, torusBulkUntouchedHam_def, torusStep1TearsAndPlaqs_def,
    show (Finset.Icc 2 1 : Finset ℕ) = ∅ by ext; simp, Finset.sum_empty, add_zero,
    sum_torusLayer_sdiff_torusL0 hLxLy (by omega) (by omega), show torusU (Lx := Lx) (Ly := Ly) 1 \
      torusL0 = torusLayer 1 \ torusL0 by rw [torusU_succ, torusU_zero, Finset.empty_union],
    sum_torusLayer_sdiff_torusL0 hLxLy le_rfl (by omega)]
  simp only [Nat.cast_one, Nat.reduceAdd, Nat.cast_ofNat]
  rw [step1_inner_22 hLy hLxLy, ← mul_assoc, ← mul_assoc, step1_dual_11 hLy hLxLy,
    Finset.sum_congr rfl fun k (hk : k ∈ Finset.Ico 3 Ly) ↦ congrArg ((g⁻¹ : ℂ) •
      extBarePlaquette (2, (k : ZMod Ly)) + (g : ℂ) • ·) (hy3 k hk), Finset.sum_congr rfl fun k
      (hk : k ∈ Finset.Ico 3 Lx) ↦ congrArg ((g⁻¹ : ℂ) • extBarePlaquette ((k : ZMod Lx), 2) +
      (g : ℂ) • ·) (hx3 k hk), Finset.sum_congr rfl fun k (hk : k ∈ Finset.Ico 2 Ly) ↦ congrArg
      ((g⁻¹ : ℂ) • extX (1, (k : ZMod Ly)) + (g : ℂ) • ·) (dual_1y_prod hLy hLxLy
      (zmod_natCast_ne_one (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2)
      (mem_torusU_1 hLy hLxLy (Or.inl rfl))), Finset.sum_congr rfl fun k (hk : k ∈ Finset.Ico 2 Lx)
      ↦ congrArg ((g⁻¹ : ℂ) • extX ((k : ZMod Lx), 1) + (g : ℂ) • ·) (dual_x1_prod hLy hLxLy
      (zmod_natCast_ne_one (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2)
      (mem_torusU_1 hLy hLxLy (Or.inr rfl)))]; abel

/-- First-step unitary equivalence `uMoveTorus 0 * uStartTorus` equals
`uMoveSeq 1 * uStartTorus`. -/
lemma uMoveSeq_one : (uMoveSeq (Lx := Lx) (Ly := Ly) 1) = uMoveTorus 0 := by
  rw [uMoveSeq_succ, uMoveSeq_zero, mul_one]

/-- Boundary-plaquette tear conversion on `L₀` under `uBulkTorus * uStartTorus` (`eqn:plaq_terms`,
L3021). -/
theorem conjStarAlgAut_uBulkTorus_uStartTorus_extPlaquette_mem_torusL0 (hLy : 3 ≤ Ly)
    (hLxLy : Ly ≤ Lx) {q : TorusSite Lx Ly} (hq : q ∈ torusL0) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (uBulkTorus * uStartTorus)
      (extPlaquette q) = ancX ⟨q, (mem_torusL0 q).mp hq⟩ * extX q := by
  rw [conjStarAlgAut_uBulkTorus_uStartTorus_extPlaquette hLy hLxLy q,
    dite_eq_left ((mem_torusL0 q).mp hq)]

/-- Sum of boundary tear terms `(g⁻¹ : ℂ) • (ancX * extX)` over `q ∈ torusL0` equals
`torusTearHam Ly g`. -/
theorem sum_torusL0_tear_eq_torusTearHam (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (g : ℝ) :
    (∑ q ∈ (torusL0 : Finset (TorusSite Lx Ly)).attach,
      (g⁻¹ : ℂ) • (ancX ⟨q.1, (mem_torusL0 q.1).mp q.2⟩ * extX q.1)) = torusTearHam Ly g := by
  let f : TorusSite Lx Ly → extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
    fun q ↦ if h : q.1 = 0 ∨ q.2 = 0 then (g⁻¹ : ℂ) • (ancX ⟨q, h⟩ * extX q) else 0
  rw [Eq.trans (Finset.sum_congr rfl fun q _ ↦ (dite_eq_left ((mem_torusL0 q.1).mp q.2)).symm)
      (Finset.sum_attach (torusL0 : Finset (TorusSite Lx Ly)) f), torusL0_sum_split (by omega)
      hLxLy, sum_Ico_split (by omega : 2 ≤ Ly - 1) (by omega : Ly - 1 < Lx), show (Finset.Ico 2 Ly :
      Finset ℕ) = Finset.Icc 2 (Ly - 1) by ext; simp; omega, show (Ly - 1) + 1 = Ly by omega]
  simp only [f, dite_eq_left (Or.inl rfl), dite_eq_left (Or.inr rfl)]
  rw [torusTearHam_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), show min Ly (Ly - 1) = Ly - 1
    by omega, sum_Icc_succ_bot (by omega : 1 ≤ Ly - 1), Finset.sum_add_distrib]
  simp only [Nat.cast_one, show (1 + 1 : ℕ) = 2 from rfl]; abel

/-- Full bulk-sweep Hamiltonian decomposition under `uBulkTorus * uStartTorus` (just before
$\mathcal{U}_f$, featuring `torusTearHam Ly g`, L2623–2629 and `eqn:plaq_terms` L3018–3022). -/
theorem conjStarAlgAut_uBulkTorus_uStartTorus_extXuMooreHam (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uBulkTorus * uStartTorus) (extXuMooreHam g) =
      torusTearHam Ly g + (∑ q : TorusSite Lx Ly, (g : ℂ) • (pauliZProd (((plaquetteCorners
        (q - (1, 1)) \ (startCzAncNb q).image Subtype.val)).image physIdx) *
        pauliZProd ((startCzAncNb q).image ancIdx))) +
        ∑ q ∈ Finset.univ \ torusL0, (g⁻¹ : ℂ) • extX q := by
  rw [extXuMooreHam_def, map_sum]; simp_rw [map_add, map_smul,
    conjStarAlgAut_uBulkTorus_uStartTorus_extX hLy hLxLy, Finset.sum_add_distrib]
  rw [← Finset.sum_sdiff (Finset.subset_univ (torusL0 : Finset _)), show ∀ A B C : extSpace Lx Ly
    →ₗ[ℂ] extSpace Lx Ly, (A + B) + C = B + C + A from fun _ _ _ ↦ by abel]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) ?_
  · rw [← Finset.sum_attach (torusL0 : Finset (TorusSite Lx Ly)) (fun q ↦ (g⁻¹ : ℂ) •
        Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (uBulkTorus * uStartTorus)
          (extPlaquette q)), ← sum_torusL0_tear_eq_torusTearHam hLy hLxLy g]
    exact Finset.sum_congr rfl fun q _ ↦
      by rw [conjStarAlgAut_uBulkTorus_uStartTorus_extPlaquette_mem_torusL0 hLy hLxLy q.2]
  · exact Finset.sum_congr rfl fun q hq ↦ by
      rw [Finset.mem_sdiff, mem_torusL0] at hq
      rw [conjStarAlgAut_uBulkTorus_uStartTorus_extPlaquette hLy hLxLy q, dite_eq_right hq.2]

end Step1AndFullBulkSweep

end Papers.arxiv_2512_21436
