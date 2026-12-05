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

public import Papers.arxiv_2512_21436.TorusCircuitSteps

/-!
# Bulk Defect-Movement Sweep and Tear Formation on the Torus

Proves the conjugation action of the sequential defect-movement layers `uMoveTorus m`,
partial sweeps `uMoveSeq m`, final boundary layer `uFinalTorus`, and combined bulk sweep
`uBulkTorus = uFinalTorus * uMoveSeq (Ly - 1)` on boundary ancillas, minimally gauged
plaquettes `extPlaquette q`, physical operators `extX q`, and the Hamiltonian `extXuMooreHam`:

- **Ancilla commutation**: `uMoveTorus m`, `uMoveSeq m`, `uFinalTorus`, and `uBulkTorus` fix
  `ancX s`, `ancZ s`, and `pauliZProd (szA.image ancIdx)`.
- **Plaquette sweep invariant**: `uMoveSeq m * uStartTorus` maps `extPlaquette q` to
  `moveSeqExtPlaqTarget m q`, and `uBulkTorus * uStartTorus` maps `extPlaquette q` to
  `ancX ⟨q, h⟩ * extX q` on $L_0$ and `extX q` in the bulk (`eqn:plaq_terms`, L3021).
- **Physical-$X$ sweep invariant**: `uMoveSeq m` maps `extX q` to `moveSeqExtXTarget m q`, and
  `uBulkTorus` maps `extX q` to the $Z$-plaquette on `plaquetteCorners (q - (1, 1))` minus
  `startCzAncNb q`.
- **Tear Hamiltonian and first-step motion**: defines `torusTearHam m g`, repairing the
  $k = L_y$ index collision and missing $(0, 0)$ boundary tear in SM Eq. `eqn:tear_terms`
  (L2627–2628), and verifies `conjStarAlgAut_uMoveSeq1_uStart_extXuMooreHam` matching
  Eq. `eqn:u1_defect_motion_result` (L2997–3008, correcting the swapped $\hat{x}/\hat{y}$ indices
  in L3003–3004 of `NEW-PRL.tex` so each $L_1$ term pairs $Z_q Z_{q-\hat y}$ with
  $\sigma^z_{\bar q - \hat x} \sigma^z_{\bar q - \hat x - \hat y}$ when $q_y > q_x = 1$ and
  symmetrically when $q_x > q_y = 1$).
-/

public section

open QuantumInformation

namespace Papers.arxiv_2512_21436

section LocalHelpers

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

private lemma zmod_one_ne_zero'' {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  simpa using zmod_natCast_ne_zero (n := n) (k := 1) le_rfl (by omega)

private lemma zmod_add_one_ne_self {n : ℕ} (hn : 2 ≤ n) (a : ZMod n) :
    a + 1 ≠ a := fun h ↦ zmod_one_ne_zero'' hn (by linear_combination h)

private lemma zmod_natCast_ne_add_one {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ((k : ℕ) : ZMod n) ≠ ((k + 1 : ℕ) : ZMod n) := by
  intro h; have h1 : (1 : ZMod n) = 0 := by
    have := congr_arg (· - (k : ZMod n)) h
    simpa [Nat.cast_add] using this.symm
  exact zmod_one_ne_zero'' hn h1

private lemma zmod_eq_natCast_iff_val {n : ℕ} [NeZero n] {k : ℕ} (hk : k < n) (a : ZMod n) :
    a = (k : ZMod n) ↔ a.val = k :=
  ⟨fun h ↦ h ▸ ZMod.val_natCast_of_lt hk, fun h ↦ by rw [← ZMod.natCast_zmod_val a, h]⟩

private lemma zmod_natCast_eq_iff_val {n : ℕ} [NeZero n] (_hn : 2 ≤ n) {j : ℕ}
    (hj : j ∈ Set.Icc 1 n) {x : ZMod n} (hx : x ≠ 0) :
    ((j : ℕ) : ZMod n) = x ↔ j = x.val := by
  rw [Set.mem_Icc] at hj
  have hxv := zmod_val_mem_Ico hx
  exact ⟨fun h ↦ zmod_natCast_injOn_Icc (n := n) (a := 2) (b := n) le_rfl le_rfl
      ⟨by omega, hj.2⟩ ⟨hxv.1, hxv.2.le⟩ (h.trans (ZMod.natCast_zmod_val x).symm),
    fun h ↦ h ▸ ZMod.natCast_zmod_val x⟩

private lemma zmod_natCast_eq_add_one_iff {n : ℕ} [NeZero n] (_hn : 2 ≤ n) {j : ℕ}
    (hj : j ∈ Set.Icc 1 n) (x : ZMod n) :
    ((j : ℕ) : ZMod n) = x + 1 ↔ j = x.val + 1 := by
  rw [Set.mem_Icc] at hj
  have hlt := ZMod.val_lt x
  have hsum : ((x.val + 1 : ℕ) : ZMod n) = x + 1 := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  exact ⟨fun h ↦ zmod_natCast_injOn_Icc (n := n) (a := 2) (b := n) le_rfl le_rfl
      ⟨by omega, hj.2⟩ ⟨by omega, by omega⟩ (h.trans hsum.symm),
    fun h ↦ h ▸ hsum⟩

private lemma zmod_sub_one_val {n : ℕ} [NeZero n] {a : ZMod n} (ha : a ≠ 0) :
    (a - 1).val = a.val - 1 := by
  have h := zmod_val_mem_Ico ha
  conv_lhs => rw [← ZMod.natCast_zmod_val a, show a.val = (a.val - 1) + 1 by omega]
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ZMod.val_natCast_of_lt (by omega)]

private lemma zmod_neg_one_val {n : ℕ} (hn : 1 ≤ n) : (-1 : ZMod n).val = n - 1 := by
  have h : (-1 : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_sub hn, ZMod.natCast_self, zero_sub, Nat.cast_one]
  rw [h, ZMod.val_natCast_of_lt (by omega)]

private lemma symmDiff_empty_r {α : Type*} [DecidableEq α] (s : Finset α) :
    symmDiff s ∅ = s := by rw [← Finset.bot_eq_empty, symmDiff_bot]

private lemma symmDiff_empty_l {α : Type*} [DecidableEq α] (s : Finset α) :
    symmDiff ∅ s = s := by rw [← Finset.bot_eq_empty, bot_symmDiff]

private lemma mem_czEdgeFlip_singleton {α : Type*} [DecidableEq α] {u v x b : α} (huv : u ≠ v) :
    b ∈ symmDiff (if u ∈ ({x} : Finset α) then ({v} : Finset α) else ∅)
        (if v ∈ ({x} : Finset α) then ({u} : Finset α) else ∅) ↔
      (u = x ∧ b = v) ∨ (v = x ∧ b = u) := by
  by_cases hu : u = x <;> by_cases hv : v = x
  · exact absurd (hu.trans hv.symm) huv
  all_goals simp [hu, hv, Finset.mem_symmDiff]

private lemma mem_torusLayer_lt_iff {m : ℕ} (hm : m < Ly) (p : TorusSite Lx Ly) :
    p ∈ (torusLayer (Lx := Lx) (Ly := Ly) m) ↔
      (m ≤ p.1.val ∧ m ≤ p.2.val ∧ (p.1.val = m ∨ p.2.val = m)) ∨
      p = (0, (m : ZMod Ly)) ∨ p = ((m : ZMod Lx), 0) := by
  rw [torusLayer_lt hm, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and]

private lemma mem_torusLayer_ge_iff {m : ℕ} (hm : Ly ≤ m) (p : TorusSite Lx Ly) :
    p ∈ (torusLayer (Lx := Lx) (Ly := Ly) m) ↔ p = (0, 0) ∨ (m ≤ p.1.val ∧ p.2 = 0) := by
  rw [torusLayer_ge hm, Finset.mem_insert, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

private lemma pauliZProd_pair_phys {a b : TorusSite Lx Ly} (hab : a ≠ b) :
    pauliZProd ({physIdx a, physIdx b} : Finset (ExtQubit Lx Ly)) = extZ a * extZ b := by
  rw [pauliZProd_insert_notMem (by simpa [physIdx_inj] using hab), pauliZProd_singleton,
    extZ_def, extZ_def]

private lemma conjStarAlgAut_uFinalTorus_of_disjoint
    {sxP szP : Finset (TorusSite Lx Ly)} (hxL : Disjoint sxP (torusLayer Ly))
    (hzL : Disjoint szP (torusLayer Ly)) (sxA szA : Finset (BoundarySite Lx Ly)) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uFinalTorus
      (pauliXProd (sxP.image physIdx ∪ sxA.image ancIdx) *
        pauliZProd (szP.image physIdx ∪ szA.image ancIdx)) =
      pauliXProd (sxP.image physIdx ∪ sxA.image ancIdx) *
        pauliZProd (szP.image physIdx ∪ szA.image ancIdx) := by
  classical
  let sx := sxP.image (physIdx (Lx := Lx) (Ly := Ly)) ∪ sxA.image ancIdx
  let sz := szP.image (physIdx (Lx := Lx) (Ly := Ly)) ∪ szA.image ancIdx
  have hLyPos : 1 ≤ Ly := NeZero.pos Ly
  have hmemLy : ∀ k ∈ Set.Icc Ly Lx, ((k : ZMod Lx), (0 : ZMod Ly)) ∈ torusLayer Ly :=
    fun k hk ↦ by
      rw [mem_torusLayer_ge_iff le_rfl]
      rcases Nat.eq_or_lt_of_le hk.2 with rfl | hlt
      · exact Or.inl (by simp)
      · exact Or.inr ⟨by rw [ZMod.val_natCast_of_lt hlt]; exact hk.1, rfl⟩
  have hcx : Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (cxStaircase (Ly + 1) Lx (fun k ↦ physIdx ((k : ZMod Lx), 0)))
      (pauliXProd sx * pauliZProd sz) = pauliXProd sx * pauliZProd sz := by
    by_cases hlt : Lx < Ly + 1
    · rw [cxStaircase_of_lt hlt, map_one]; rfl
    · have hinj : Set.InjOn (fun k : ℕ ↦ physIdx (((k : ZMod Lx), (0 : ZMod Ly))))
          (Set.Icc (Ly + 1 - 1) Lx) := fun _ ha _ hb heq ↦
        zmod_natCast_injOn_Icc (by omega) le_rfl ha hb (Prod.ext_iff.mp (physIdx_inj.mp heq)).1
      rw [conjStarAlgAut_cxStaircase (by omega) _ hinj,
        cxStaircaseXSet_of_disjoint _ (fun j hj ↦ physIdx_notMem_of_disjoint hxL
          (hmemLy j ⟨Nat.le_of_succ_le hj.1, hj.2⟩)),
        cxStaircaseZSet_of_disjoint (by omega) _ hinj (fun j hj ↦ physIdx_notMem_of_disjoint hzL
          (hmemLy j ⟨by have := hj.1; omega, hj.2⟩))]
  have hL : ∀ (S : Finset (TorusSite Lx Ly)), Disjoint S (torusLayer Ly) →
      ∀ (A : Finset (BoundarySite Lx Ly)),
      ((torusLayer Ly).image physIdx) ∩ (S.image physIdx ∪ A.image ancIdx) = ∅ :=
    fun S hS A ↦ Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hk).1 with ⟨q, hqL, rfl⟩
      exact physIdx_notMem_of_disjoint hS hqL (Finset.mem_inter.mp hk).2
  have hInter : ((torusLayer Ly).image physIdx) ∩ symmDiff sx sz = ∅ := by
    ext k
    simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.notMem_empty, iff_false, not_and]
    rintro hkL (⟨hkx, _⟩ | ⟨hkz, _⟩)
    · exact absurd (Finset.mem_inter.mpr ⟨hkL, hkx⟩)
        (Finset.eq_empty_iff_forall_notMem.mp (hL sxP hxL sxA) k)
    · exact absurd (Finset.mem_inter.mpr ⟨hkL, hkz⟩)
        (Finset.eq_empty_iff_forall_notMem.mp (hL szP hzL szA) k)
  rw [uFinalTorus_def, conjStarAlgAut_mul_apply, hcx, hadamardLayerTorus_def,
    conjStarAlgAut_hadamardProd, show ((torusLayer Ly).image physIdx) ∩ sx ∩ sz = ∅ by
      rw [hL sxP hxL sxA, Finset.empty_inter],
    Finset.card_empty, pow_zero, one_smul, hInter, symmDiff_empty_r, symmDiff_empty_r]

end LocalHelpers

section AncillaCommutation

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

private lemma conjStarAlgAut_uMoveTorus_ancWord {m : ℕ} (hLxLy : Ly ≤ Lx) (hm : m < Ly - 1)
    (sxA szA : Finset (BoundarySite Lx Ly)) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (uMoveTorus m)
      (pauliXProd (sxA.image ancIdx) * pauliZProd (szA.image ancIdx)) =
      pauliXProd (sxA.image ancIdx) * pauliZProd (szA.image ancIdx) := by
  simpa only [Finset.image_empty, Finset.empty_union] using
    conjStarAlgAut_uMoveTorus_of_disjoint_Z (Lx := Lx) (Ly := Ly) hLxLy hm
      (szP := ∅) (Finset.disjoint_empty_left _) sxA szA

private lemma conjStarAlgAut_uMoveSeq_ancWord {m : ℕ} (hLxLy : Ly ≤ Lx) (hm : m ≤ Ly - 1)
    (sxA szA : Finset (BoundarySite Lx Ly)) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (uMoveSeq m)
      (pauliXProd (sxA.image ancIdx) * pauliZProd (szA.image ancIdx)) =
      pauliXProd (sxA.image ancIdx) * pauliZProd (szA.image ancIdx) := by
  induction m with
  | zero => rw [uMoveSeq_zero, map_one]; rfl
  | succ m ih =>
      rw [uMoveSeq_succ, conjStarAlgAut_mul_apply, ih (by omega),
        conjStarAlgAut_uMoveTorus_ancWord hLxLy (by omega)]

private lemma conjStarAlgAut_uFinalTorus_ancWord (sxA szA : Finset (BoundarySite Lx Ly)) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uFinalTorus
      (pauliXProd (sxA.image ancIdx) * pauliZProd (szA.image ancIdx)) =
      pauliXProd (sxA.image ancIdx) * pauliZProd (szA.image ancIdx) := by
  simpa only [Finset.image_empty, Finset.empty_union] using
    conjStarAlgAut_uFinalTorus_of_disjoint (Lx := Lx) (Ly := Ly) (sxP := ∅) (szP := ∅)
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) sxA szA

/-- Every step unitary `uMoveTorus m` commutes with boundary ancilla `ancX s`. -/
theorem conjStarAlgAut_uMoveTorus_ancX {m : ℕ} (hLxLy : Ly ≤ Lx) (hm : m < Ly - 1)
    (s : BoundarySite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uMoveTorus m) (ancX s) = ancX s := by
  simpa only [Finset.image_singleton, Finset.image_empty, pauliXProd_singleton,
    pauliZProd_empty, mul_one, ← ancX_def] using
    conjStarAlgAut_uMoveTorus_ancWord (Lx := Lx) (Ly := Ly) hLxLy hm {s} ∅

/-- Every step unitary `uMoveTorus m` commutes with boundary ancilla `ancZ s`. -/
theorem conjStarAlgAut_uMoveTorus_ancZ {m : ℕ} (hLxLy : Ly ≤ Lx) (hm : m < Ly - 1)
    (s : BoundarySite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uMoveTorus m) (ancZ s) = ancZ s := by
  simpa only [Finset.image_empty, Finset.image_singleton, pauliXProd_empty, one_mul,
    pauliZProd_singleton, ← ancZ_def] using
    conjStarAlgAut_uMoveTorus_ancWord (Lx := Lx) (Ly := Ly) hLxLy hm ∅ {s}

/-- Every step unitary `uMoveTorus m` fixes any ancilla Pauli-$Z$ string. -/
theorem conjStarAlgAut_uMoveTorus_ancPauliZProd {m : ℕ} (hLxLy : Ly ≤ Lx) (hm : m < Ly - 1)
    (szA : Finset (BoundarySite Lx Ly)) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uMoveTorus m) (pauliZProd (szA.image ancIdx)) = pauliZProd (szA.image ancIdx) := by
  simpa only [Finset.image_empty, pauliXProd_empty, one_mul] using
    conjStarAlgAut_uMoveTorus_ancWord (Lx := Lx) (Ly := Ly) hLxLy hm ∅ szA

/-- Every prefix sweep `uMoveSeq m` (`m ≤ Ly - 1`) fixes `ancX s`. -/
theorem conjStarAlgAut_uMoveSeq_ancX {m : ℕ} (hLxLy : Ly ≤ Lx) (hm : m ≤ Ly - 1)
    (s : BoundarySite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uMoveSeq m) (ancX s) = ancX s := by
  simpa only [Finset.image_singleton, Finset.image_empty, pauliXProd_singleton,
    pauliZProd_empty, mul_one, ← ancX_def] using
    conjStarAlgAut_uMoveSeq_ancWord (Lx := Lx) (Ly := Ly) hLxLy hm {s} ∅

/-- Every prefix sweep `uMoveSeq m` (`m ≤ Ly - 1`) fixes `ancZ s`. -/
theorem conjStarAlgAut_uMoveSeq_ancZ {m : ℕ} (hLxLy : Ly ≤ Lx) (hm : m ≤ Ly - 1)
    (s : BoundarySite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uMoveSeq m) (ancZ s) = ancZ s := by
  simpa only [Finset.image_empty, Finset.image_singleton, pauliXProd_empty, one_mul,
    pauliZProd_singleton, ← ancZ_def] using
    conjStarAlgAut_uMoveSeq_ancWord (Lx := Lx) (Ly := Ly) hLxLy hm ∅ {s}

/-- Every prefix sweep `uMoveSeq m` (`m ≤ Ly - 1`) fixes any ancilla Pauli-$Z$ string. -/
theorem conjStarAlgAut_uMoveSeq_ancPauliZProd {m : ℕ} (hLxLy : Ly ≤ Lx) (hm : m ≤ Ly - 1)
    (szA : Finset (BoundarySite Lx Ly)) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uMoveSeq m) (pauliZProd (szA.image ancIdx)) = pauliZProd (szA.image ancIdx) := by
  simpa only [Finset.image_empty, pauliXProd_empty, one_mul] using
    conjStarAlgAut_uMoveSeq_ancWord (Lx := Lx) (Ly := Ly) hLxLy hm ∅ szA

/-- The final boundary layer `uFinalTorus` fixes `ancX s`. -/
theorem conjStarAlgAut_uFinalTorus_ancX (s : BoundarySite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      uFinalTorus (ancX s) = ancX s := by
  simpa only [Finset.image_singleton, Finset.image_empty, pauliXProd_singleton,
    pauliZProd_empty, mul_one, ← ancX_def] using
    conjStarAlgAut_uFinalTorus_ancWord (Lx := Lx) (Ly := Ly) {s} ∅

/-- The final boundary layer `uFinalTorus` fixes `ancZ s`. -/
theorem conjStarAlgAut_uFinalTorus_ancZ (s : BoundarySite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      uFinalTorus (ancZ s) = ancZ s := by
  simpa only [Finset.image_empty, Finset.image_singleton, pauliXProd_empty, one_mul,
    pauliZProd_singleton, ← ancZ_def] using
    conjStarAlgAut_uFinalTorus_ancWord (Lx := Lx) (Ly := Ly) ∅ {s}

/-- The final boundary layer `uFinalTorus` fixes any ancilla Pauli-$Z$ string. -/
theorem conjStarAlgAut_uFinalTorus_ancPauliZProd (szA : Finset (BoundarySite Lx Ly)) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      uFinalTorus (pauliZProd (szA.image ancIdx)) = pauliZProd (szA.image ancIdx) := by
  simpa only [Finset.image_empty, pauliXProd_empty, one_mul] using
    conjStarAlgAut_uFinalTorus_ancWord (Lx := Lx) (Ly := Ly) ∅ szA

/-- The full bulk sweep `uBulkTorus` fixes `ancX s`. -/
theorem conjStarAlgAut_uBulkTorus_ancX (hLxLy : Ly ≤ Lx) (s : BoundarySite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      uBulkTorus (ancX s) = ancX s := by
  rw [uBulkTorus_def, conjStarAlgAut_mul_apply, conjStarAlgAut_uMoveSeq_ancX hLxLy le_rfl,
    conjStarAlgAut_uFinalTorus_ancX]

/-- The full bulk sweep `uBulkTorus` fixes `ancZ s`. -/
theorem conjStarAlgAut_uBulkTorus_ancZ (hLxLy : Ly ≤ Lx) (s : BoundarySite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      uBulkTorus (ancZ s) = ancZ s := by
  rw [uBulkTorus_def, conjStarAlgAut_mul_apply, conjStarAlgAut_uMoveSeq_ancZ hLxLy le_rfl,
    conjStarAlgAut_uFinalTorus_ancZ]

/-- The full bulk sweep `uBulkTorus` fixes any ancilla Pauli-$Z$ string. -/
theorem conjStarAlgAut_uBulkTorus_ancPauliZProd (hLxLy : Ly ≤ Lx)
    (szA : Finset (BoundarySite Lx Ly)) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      uBulkTorus (pauliZProd (szA.image ancIdx)) = pauliZProd (szA.image ancIdx) := by
  rw [uBulkTorus_def, conjStarAlgAut_mul_apply,
    conjStarAlgAut_uMoveSeq_ancPauliZProd hLxLy le_rfl, conjStarAlgAut_uFinalTorus_ancPauliZProd]

end AncillaCommutation

section PlaquetteSweepInvariant

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

/-- Loop-invariant target for `Unitary.conjStarAlgAut ... (uMoveSeq m * uStartTorus)
(extPlaquette q)` at step `0 ≤ m ≤ Ly - 1`. -/
noncomputable def moveSeqExtPlaqTarget (m : ℕ) (q : TorusSite Lx Ly) :
    extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  if q = (0, 0) then
    ancX ⟨(0, 0), Or.inl rfl⟩ * extZ (0, 0)
  else if h2 : q.2 = 0 then
    if q.1.val ≤ m then ancX ⟨q, Or.inr h2⟩ * extX q
    else ancX ⟨q, Or.inr h2⟩ * extZ q * extZ (q + (1, 0))
  else if h1 : q.1 = 0 then
    if q.2.val ≤ m then ancX ⟨q, Or.inl h1⟩ * extX q
    else ancX ⟨q, Or.inl h1⟩ * extZ q * extZ (q + (0, 1))
  else
    if q ∈ torusU m then extX q else extBarePlaquette q

lemma moveSeqExtPlaqTarget_def (m : ℕ) (q : TorusSite Lx Ly) :
    moveSeqExtPlaqTarget (Lx := Lx) (Ly := Ly) m q =
      if q = (0, 0) then ancX ⟨(0, 0), Or.inl rfl⟩ * extZ (0, 0)
      else if h2 : q.2 = 0 then
        if q.1.val ≤ m then ancX ⟨q, Or.inr h2⟩ * extX q
        else ancX ⟨q, Or.inr h2⟩ * extZ q * extZ (q + (1, 0))
      else if h1 : q.1 = 0 then
        if q.2.val ≤ m then ancX ⟨q, Or.inl h1⟩ * extX q
        else ancX ⟨q, Or.inl h1⟩ * extZ q * extZ (q + (0, 1))
      else if q ∈ torusU m then extX q else extBarePlaquette q := by rfl

private lemma moveSeqExtPlaqTarget_00 (m : ℕ) :
    moveSeqExtPlaqTarget (Lx := Lx) (Ly := Ly) m (0, 0) =
      ancX ⟨(0, 0), Or.inl rfl⟩ * extZ (0, 0) := by simp [moveSeqExtPlaqTarget_def]

private lemma moveSeqExtPlaqTarget_x0_le (m : ℕ) {q : TorusSite Lx Ly} (h0 : q ≠ (0, 0))
    (h2 : q.2 = 0) (hle : q.1.val ≤ m) :
    moveSeqExtPlaqTarget (Lx := Lx) (Ly := Ly) m q = ancX ⟨q, Or.inr h2⟩ * extX q := by
  simp [moveSeqExtPlaqTarget_def, h0, h2, hle]

private lemma moveSeqExtPlaqTarget_x0_gt (m : ℕ) {q : TorusSite Lx Ly} (h0 : q ≠ (0, 0))
    (h2 : q.2 = 0) (hgt : ¬ q.1.val ≤ m) :
    moveSeqExtPlaqTarget (Lx := Lx) (Ly := Ly) m q =
      ancX ⟨q, Or.inr h2⟩ * extZ q * extZ (q + (1, 0)) := by
  simp [moveSeqExtPlaqTarget_def, h0, h2, hgt]

private lemma moveSeqExtPlaqTarget_0y_le (m : ℕ) {q : TorusSite Lx Ly} (h0 : q ≠ (0, 0))
    (h2 : q.2 ≠ 0) (h1 : q.1 = 0) (hle : q.2.val ≤ m) :
    moveSeqExtPlaqTarget (Lx := Lx) (Ly := Ly) m q = ancX ⟨q, Or.inl h1⟩ * extX q := by
  simp [moveSeqExtPlaqTarget_def, h0, h2, h1, hle]

private lemma moveSeqExtPlaqTarget_0y_gt (m : ℕ) {q : TorusSite Lx Ly} (h0 : q ≠ (0, 0))
    (h2 : q.2 ≠ 0) (h1 : q.1 = 0) (hgt : ¬ q.2.val ≤ m) :
    moveSeqExtPlaqTarget (Lx := Lx) (Ly := Ly) m q =
      ancX ⟨q, Or.inl h1⟩ * extZ q * extZ (q + (0, 1)) := by
  simp [moveSeqExtPlaqTarget_def, h0, h2, h1, hgt]

private lemma moveSeqExtPlaqTarget_bulk_mem (m : ℕ) {q : TorusSite Lx Ly} (h2 : q.2 ≠ 0)
    (h1 : q.1 ≠ 0) (hU : q ∈ torusU m) :
    moveSeqExtPlaqTarget (Lx := Lx) (Ly := Ly) m q = extX q := by
  rw [moveSeqExtPlaqTarget_def]; simp [show q ≠ (0, 0) by simp [Prod.ext_iff, h1], h2, h1, hU]

private lemma moveSeqExtPlaqTarget_bulk_notMem (m : ℕ) {q : TorusSite Lx Ly} (h2 : q.2 ≠ 0)
    (h1 : q.1 ≠ 0) (hU : q ∉ torusU m) :
    moveSeqExtPlaqTarget (Lx := Lx) (Ly := Ly) m q = extBarePlaquette q := by
  rw [moveSeqExtPlaqTarget_def]; simp [show q ≠ (0, 0) by simp [Prod.ext_iff, h1], h2, h1, hU]

private lemma uMoveTorus_extZ_pair_of_fix {m : ℕ} (hLxLy : Ly ≤ Lx) (hm : m < Ly - 1)
    {p1 p2 : TorusSite Lx Ly} (hp12 : p1 ≠ p2)
    (hp1L : p1 ∈ (torusLayer (Lx := Lx) (Ly := Ly) (m + 1)))
    (hp2L : p2 ∉ (torusLayer (Lx := Lx) (Ly := Ly) (m + 1)))
    (hcxZ : moveCxZ m {physIdx p1, physIdx p2} = {physIdx p1, physIdx p2})
    (hCzDisj : ∀ q ∈ (torusLayer (Lx := Lx) (Ly := Ly) (m + 1) \
        {(0, ((m + 1 : ℕ) : ZMod Ly)), (((m + 1 : ℕ) : ZMod Lx), 0)}), q ≠ p1)
    (h02 : ((0 : ZMod Lx), ((m + 2 : ℕ) : ZMod Ly)) ≠ p1)
    (h20 : (((m + 2 : ℕ) : ZMod Lx), (0 : ZMod Ly)) ≠ p1)
    (hU0 : symmDiff (symmDiff {physIdx p2}
        (if physIdx (0, ((m + 1 : ℕ) : ZMod Ly)) = physIdx p1 then
          ({physIdx (0, ((m + 2 : ℕ) : ZMod Ly))} : Finset (ExtQubit Lx Ly)) else ∅))
        (if physIdx (((m + 1 : ℕ) : ZMod Lx), 0) = physIdx p1 then
          ({physIdx (((m + 2 : ℕ) : ZMod Lx), 0)} : Finset (ExtQubit Lx Ly)) else ∅) = ∅) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (uMoveTorus m)
      (extZ p1 * extZ p2) = extX p1 := by
  classical
  let sz : Finset (ExtQubit Lx Ly) := {physIdx p1, physIdx p2}
  have hcxX : moveCxX (Lx := Lx) (Ly := Ly) m ∅ = ∅ := by
    rw [moveCxX_def, cxStaircaseXSet_of_disjoint _ (fun _ _ ↦ Finset.notMem_empty _),
      cxStaircaseXSet_of_disjoint _ (fun _ _ ↦ Finset.notMem_empty _)]
  have hI : ((torusLayer (m + 1)).image physIdx) ∩ symmDiff ∅ sz = {physIdx p1} := by
    rw [symmDiff_empty_l]; ext k
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ h ▸ ⟨⟨p1, hp1L, rfl⟩, Finset.mem_insert_self _ _⟩⟩
    rintro ⟨⟨q, hqL, rfl⟩, h⟩
    simp only [sz, Finset.mem_insert, Finset.mem_singleton, physIdx_inj] at h
    rcases h with rfl | rfl; exacts [rfl, absurd hqL hp2L]
  have hmoX : moveOutX m ∅ sz = {physIdx p1} := by
    rw [moveOutX_def, hcxX, hcxZ, hI, symmDiff_empty_l]
  have hmHZ : moveHZ m ∅ sz = {physIdx p2} := by
    rw [moveHZ_def, hcxX, hcxZ, hI]; ext k
    by_cases h1 : k = physIdx p1 <;> by_cases h2 : k = physIdx p2 <;>
      simp [Finset.mem_symmDiff, h1, h2, physIdx_inj, hp12, hp12.symm]
  have hCzMem : ∀ e ∈ (torusMoveCzEdges (Lx := Lx) (Ly := Ly) m),
      e.1 ≠ physIdx p1 ∧ e.2 ≠ physIdx p1 := fun e he ↦ by
    rw [torusMoveCzEdges_def] at he; rcases Finset.mem_image.mp he with ⟨qd, hqd, rfl⟩
    exact ⟨fun h ↦ hCzDisj qd.1 (Finset.mem_product.mp (Finset.mem_filter.mp hqd).1).1
        (physIdx_inj.mp h), fun h ↦ (Finset.mem_filter.mp hqd).2 (physIdx_inj.mp h ▸ hp1L)⟩
  have hCz : (torusMoveCzEdges m).filter
      (fun e ↦ e.1 ∈ moveOutX m ∅ sz ∧ e.2 ∈ moveOutX m ∅ sz) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun e he h ↦ by
      simp only [hmoX, Finset.mem_singleton] at h; exact (hCzMem e he).1 h.1
  have hres := conjStarAlgAut_uMoveTorus_pauliWord hLxLy hm ∅ sz
    (by rw [hcxX, Finset.inter_empty, Finset.empty_inter]) hCz
    (by simp only [hmoX, Finset.mem_singleton, physIdx_inj]; exact fun h ↦ h20 h.2)
    (by simp only [hmoX, Finset.mem_singleton, physIdx_inj]; exact fun h ↦ h02 h.2)
  have hfold : symmDiffFold (torusMoveCzEdges (Lx := Lx) (Ly := Ly) m)
      (fun e ↦ symmDiff (if e.1 ∈ ({physIdx p1} : Finset _) then {e.2} else ∅)
        (if e.2 ∈ ({physIdx p1} : Finset _) then {e.1} else ∅)) = ∅ :=
    symmDiffFold_eq_empty _ _ fun e he ↦ by simp [(hCzMem e he).1, (hCzMem e he).2]
  have hmOZ : moveOutZ m ∅ sz = ∅ := by
    rw [moveOutZ_def, hmHZ, hmoX]; dsimp only; rw [hfold, symmDiff_empty_r]
    simp only [Finset.mem_singleton, physIdx_inj, h02, ↓reduceIte, h20, symmDiff_empty_r]
    simpa only [physIdx_inj] using hU0
  rw [pauliXProd_empty, one_mul, pauliZProd_pair_phys hp12, hmoX, hmOZ, pauliXProd_singleton,
    pauliZProd_empty, mul_one, ← extX_def] at hres
  exact hres

private lemma uMoveTorus_extZ_pair_x0 (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) {m : ℕ}
    (hm : m < Ly - 1) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (uMoveTorus m)
      (extZ (((m + 1 : ℕ) : ZMod Lx), 0) * extZ (((m + 2 : ℕ) : ZMod Lx), 0)) =
      extX (((m + 1 : ℕ) : ZMod Lx), 0) := by
  let p1 : TorusSite Lx Ly := (((m + 1 : ℕ) : ZMod Lx), 0)
  let p2 : TorusSite Lx Ly := (((m + 2 : ℕ) : ZMod Lx), 0)
  have hp1ne0 : ((m + 1 : ℕ) : ZMod Lx) ≠ 0 :=
    zmod_natCast_ne_zero (n := Lx) (by omega) (by omega)
  have hp12 : p1 ≠ p2 :=
    fun h ↦ zmod_natCast_ne_add_one (n := Lx) (by omega) (m + 1) (Prod.ext_iff.mp h).1
  have hp1L : p1 ∈ (torusLayer (Lx := Lx) (Ly := Ly) (m + 1)) := by
    rw [mem_torusLayer_lt_iff (by omega)]; exact Or.inr (Or.inr rfl)
  have hp2L : p2 ∉ (torusLayer (Lx := Lx) (Ly := Ly) (m + 1)) := by
    rw [mem_torusLayer_lt_iff (by omega)]; rintro (⟨_, h2, _⟩ | h | h)
    · rw [ZMod.val_zero] at h2; omega
    · exact zmod_natCast_ne_zero (n := Ly) (by omega) (by omega) (Prod.ext_iff.mp h).2.symm
    · exact hp12 (Prod.ext (Prod.ext_iff.mp h).1.symm rfl)
  have hcxZ : moveCxZ m {physIdx p1, physIdx p2} = {physIdx p1, physIdx p2} := by
    have hH0 := cxStaircaseZSet_of_disjoint (by omega)
      (fun k : ℕ ↦ physIdx ((k : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly))) (injOn_moveH m)
      (sz := {physIdx p1, physIdx p2}) fun j _ h ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, physIdx_inj] at h
        rcases h with h | h <;> exact zmod_natCast_ne_zero (n := Ly) (by omega) (by omega)
          (Prod.ext_iff.mp h).2
    have hV0 := cxStaircaseZSet_singleton_top (by omega)
      (fun k : ℕ ↦ physIdx (((m + 1 : ℕ) : ZMod Lx), (k : ZMod Ly))) (injOn_moveV m)
      (sz := {physIdx p1, physIdx p2}) fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, physIdx_inj]
        refine ⟨?_, fun h ↦ Or.inl (Prod.ext rfl (by rw [h, ZMod.natCast_self]))⟩
        rintro (h | h)
        · by_contra hne; exact zmod_natCast_ne_zero (n := Ly) (by have := hj.1; omega)
            (Nat.lt_of_le_of_ne hj.2 hne) (Prod.ext_iff.mp h).2
        · exact absurd (Prod.ext_iff.mp h).1
            (zmod_natCast_ne_add_one (n := Lx) (by omega) (m + 1))
    rw [moveCxZ_def, hH0, hV0]
  have h01 : (0, ((m + 1 : ℕ) : ZMod Ly)) ≠ p1 := fun h ↦ hp1ne0 (Prod.ext_iff.mp h).1.symm
  have hU0 : symmDiff (symmDiff {physIdx p2}
      (if physIdx (0, ((m + 1 : ℕ) : ZMod Ly)) = physIdx p1 then
        ({physIdx (0, ((m + 2 : ℕ) : ZMod Ly))} : Finset (ExtQubit Lx Ly)) else ∅))
      (if physIdx (((m + 1 : ℕ) : ZMod Lx), 0) = physIdx p1 then
        ({physIdx (((m + 2 : ℕ) : ZMod Lx), 0)} : Finset (ExtQubit Lx Ly)) else ∅) = ∅ := by
    simp only [physIdx_inj, h01, ↓reduceIte, symmDiff_empty_r]
    change symmDiff {physIdx p2} (if p1 = p1 then {physIdx p2} else ∅) = ∅; simp [symmDiff_self]
  exact uMoveTorus_extZ_pair_of_fix hLxLy hm hp12 hp1L hp2L hcxZ
    (fun q hq h ↦
      (Finset.mem_sdiff.mp hq).2 (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h)))
    (fun h ↦ hp1ne0 (Prod.ext_iff.mp h).1.symm) hp12.symm hU0

private lemma uMoveTorus_extZ_pair_0y (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) {m : ℕ}
    (hm : m < Ly - 1) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (uMoveTorus m)
      (extZ (0, ((m + 1 : ℕ) : ZMod Ly)) * extZ (0, ((m + 2 : ℕ) : ZMod Ly))) =
      extX (0, ((m + 1 : ℕ) : ZMod Ly)) := by
  let p1 : TorusSite Lx Ly := (0, ((m + 1 : ℕ) : ZMod Ly))
  let p2 : TorusSite Lx Ly := (0, ((m + 2 : ℕ) : ZMod Ly))
  have hp1ne0 : ((m + 1 : ℕ) : ZMod Ly) ≠ 0 :=
    zmod_natCast_ne_zero (n := Ly) (by omega) (by omega)
  have hp12 : p1 ≠ p2 :=
    fun h ↦ zmod_natCast_ne_add_one (n := Ly) (by omega) (m + 1) (Prod.ext_iff.mp h).2
  have hp1L : p1 ∈ (torusLayer (Lx := Lx) (Ly := Ly) (m + 1)) := by
    rw [mem_torusLayer_lt_iff (by omega)]; exact Or.inr (Or.inl rfl)
  have hp2L : p2 ∉ (torusLayer (Lx := Lx) (Ly := Ly) (m + 1)) := by
    rw [mem_torusLayer_lt_iff (by omega)]; rintro (⟨h1, _, _⟩ | h | h)
    · rw [ZMod.val_zero] at h1; omega
    · exact hp12 (Prod.ext rfl (Prod.ext_iff.mp h).2.symm)
    · exact zmod_natCast_ne_zero (n := Lx) (by omega) (by omega) (Prod.ext_iff.mp h).1.symm
  have hcxZ : moveCxZ m {physIdx p1, physIdx p2} = {physIdx p1, physIdx p2} := by
    have hH0 := cxStaircaseZSet_singleton_top (by omega)
      (fun k : ℕ ↦ physIdx ((k : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly))) (injOn_moveH m)
      (sz := {physIdx p1, physIdx p2}) fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, physIdx_inj]
        refine ⟨?_, fun h ↦ Or.inl (Prod.ext (by rw [h, ZMod.natCast_self]) rfl)⟩
        rintro (h | h)
        · by_contra hne; exact zmod_natCast_ne_zero (n := Lx) (by have := hj.1; omega)
            (Nat.lt_of_le_of_ne hj.2 hne) (Prod.ext_iff.mp h).1
        · exact absurd (Prod.ext_iff.mp h).2
            (zmod_natCast_ne_add_one (n := Ly) (by omega) (m + 1))
    have hV0 := cxStaircaseZSet_of_disjoint (by omega)
      (fun k : ℕ ↦ physIdx (((m + 1 : ℕ) : ZMod Lx), (k : ZMod Ly))) (injOn_moveV m)
      (sz := {physIdx p1, physIdx p2}) fun j _ h ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, physIdx_inj] at h
        rcases h with h | h <;> exact zmod_natCast_ne_zero (n := Lx) (by omega) (by omega)
          (Prod.ext_iff.mp h).1
    rw [moveCxZ_def, hH0, hV0]
  have h10 : (((m + 1 : ℕ) : ZMod Lx), (0 : ZMod Ly)) ≠ p1 :=
    fun h ↦ hp1ne0 (Prod.ext_iff.mp h).2.symm
  have hU0 : symmDiff (symmDiff {physIdx p2}
      (if physIdx (0, ((m + 1 : ℕ) : ZMod Ly)) = physIdx p1 then
        ({physIdx (0, ((m + 2 : ℕ) : ZMod Ly))} : Finset (ExtQubit Lx Ly)) else ∅))
      (if physIdx (((m + 1 : ℕ) : ZMod Lx), 0) = physIdx p1 then
        ({physIdx (((m + 2 : ℕ) : ZMod Lx), 0)} : Finset (ExtQubit Lx Ly)) else ∅) = ∅ := by
    simp only [physIdx_inj, h10, ↓reduceIte, symmDiff_empty_r]
    change symmDiff {physIdx p2} (if p1 = p1 then {physIdx p2} else ∅) = ∅; simp [symmDiff_self]
  exact uMoveTorus_extZ_pair_of_fix hLxLy hm hp12 hp1L hp2L hcxZ
    (fun q hq h ↦ (Finset.mem_sdiff.mp hq).2 (Finset.mem_insert_self _ _ |> fun H ↦ h ▸ H))
    hp12.symm (fun h ↦ hp1ne0 (Prod.ext_iff.mp h).2.symm) hU0

private lemma uMoveTorus_extBarePlaquette_of_mem_layer (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    {m : ℕ} (hm : m < Ly - 1) {q : TorusSite Lx Ly}
    (hq : q ∈ (torusLayer (Lx := Lx) (Ly := Ly) (m + 1)) \ torusL0) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (uMoveTorus m)
      (extBarePlaquette q) = extX q := by
  classical
  have hmLt : m + 1 < Ly := by omega
  have hmLx : m + 1 < Lx := by omega
  have hmin : min q.1.val q.2.val = m + 1 :=
    (mem_torusLayer_sdiff_torusL0 (by omega) hmLt q).mp hq
  have hq1_ge : m + 1 ≤ q.1.val := hmin ▸ min_le_left q.1.val q.2.val
  have hq2_ge : m + 1 ≤ q.2.val := hmin ▸ min_le_right q.1.val q.2.val
  have hqL : q ∈ torusLayer (Lx := Lx) (Ly := Ly) (m + 1) := (Finset.mem_sdiff.mp hq).1
  have hnotL0 : ¬ (q.1 = 0 ∨ q.2 = 0) := mt (mem_torusL0 q).mpr (Finset.mem_sdiff.mp hq).2
  have hq1_0 : q.1 ≠ 0 := fun h ↦ hnotL0 (Or.inl h)
  have hq2_0 : q.2 ≠ 0 := fun h ↦ hnotL0 (Or.inr h)
  have hq_not01 : q ≠ (0, ((m + 1 : ℕ) : ZMod Ly)) := fun h ↦ hq1_0 (Prod.ext_iff.mp h).1
  have hq_not10 : q ≠ (((m + 1 : ℕ) : ZMod Lx), 0) := fun h ↦ hq2_0 (Prod.ext_iff.mp h).2
  let sz : Finset (ExtQubit Lx Ly) := (plaquetteCorners q).image physIdx
  have hcxX : moveCxX (Lx := Lx) (Ly := Ly) m ∅ = ∅ := by
    rw [moveCxX_def, cxStaircaseXSet_of_disjoint _ (fun _ _ ↦ Finset.notMem_empty _),
      cxStaircaseXSet_of_disjoint _ (fun _ _ ↦ Finset.notMem_empty _)]
  have hq_x_mem : ∀ j ∈ Set.Icc (m + 1) Lx,
      physIdx ((j : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly)) ∈ sz ↔
        (q.2.val = m + 1 ∧ (j = q.1.val ∨ j = q.1.val + 1)) := fun j hj ↦ by
    rw [Set.mem_Icc] at hj
    have h2 : q.2 = ((m + 1 : ℕ) : ZMod Ly) ↔ q.2.val = m + 1 := zmod_eq_natCast_iff_val hmLt q.2
    have h2' : ((m + 1 : ℕ) : ZMod Ly) ≠ q.2 + 1 := fun h ↦ by
      have := (zmod_natCast_eq_add_one_iff (by omega) ⟨by omega, hmLt.le⟩ q.2).mp h; omega
    have h1 := zmod_natCast_eq_iff_val (by omega : 2 ≤ Lx) ⟨by omega, hj.2⟩ hq1_0
    have h1' := zmod_natCast_eq_add_one_iff (by omega : 2 ≤ Lx) ⟨by omega, hj.2⟩ q.1
    simp only [sz, Finset.mem_image, physIdx_inj]; refine ⟨?_, fun ⟨hq2v, h⟩ ↦ ?_⟩
    · rintro ⟨p, hp, he⟩; rcases mem_plaquetteCorners.mp hp with rfl | rfl | rfl | rfl
      · exact ⟨h2.mp (Prod.ext_iff.mp he).2, Or.inl (h1.mp (Prod.ext_iff.mp he).1.symm)⟩
      · exact ⟨h2.mp (by simpa using (Prod.ext_iff.mp he).2),
          Or.inr (h1'.mp (by simpa using (Prod.ext_iff.mp he).1.symm))⟩
      · exact absurd (Prod.ext_iff.mp he).2.symm h2'
      · exact absurd (by simpa using (Prod.ext_iff.mp he).2.symm) h2'
    · rcases h with rfl | rfl
      · exact ⟨q, mem_plaquetteCorners.mpr (Or.inl rfl), Prod.ext (h1.mpr rfl).symm (h2.mpr hq2v)⟩
      · exact ⟨q + (1, 0), mem_plaquetteCorners.mpr (Or.inr (Or.inl rfl)),
          Prod.ext (by simp) (by simp [h2.mpr hq2v])⟩
  have hq_y_mem : ∀ j ∈ Set.Icc (m + 1) Ly,
      physIdx (((m + 1 : ℕ) : ZMod Lx), (j : ZMod Ly)) ∈ sz ↔
        (q.1.val = m + 1 ∧ (j = q.2.val ∨ j = q.2.val + 1)) := fun j hj ↦ by
    rw [Set.mem_Icc] at hj
    have h1 : q.1 = ((m + 1 : ℕ) : ZMod Lx) ↔ q.1.val = m + 1 := zmod_eq_natCast_iff_val hmLx q.1
    have h1' : ((m + 1 : ℕ) : ZMod Lx) ≠ q.1 + 1 := fun h ↦ by
      have := (zmod_natCast_eq_add_one_iff (by omega) ⟨by omega, hmLx.le⟩ q.1).mp h; omega
    have h2 := zmod_natCast_eq_iff_val (by omega : 2 ≤ Ly) ⟨by omega, hj.2⟩ hq2_0
    have h2' := zmod_natCast_eq_add_one_iff (by omega : 2 ≤ Ly) ⟨by omega, hj.2⟩ q.2
    simp only [sz, Finset.mem_image, physIdx_inj]; refine ⟨?_, fun ⟨hq1v, h⟩ ↦ ?_⟩
    · rintro ⟨p, hp, he⟩; rcases mem_plaquetteCorners.mp hp with rfl | rfl | rfl | rfl
      · exact ⟨h1.mp (Prod.ext_iff.mp he).1, Or.inl (h2.mp (Prod.ext_iff.mp he).2.symm)⟩
      · exact absurd (Prod.ext_iff.mp he).1.symm h1'
      · exact ⟨h1.mp (by simpa using (Prod.ext_iff.mp he).1),
          Or.inr (h2'.mp (by simpa using (Prod.ext_iff.mp he).2.symm))⟩
      · exact absurd (by simpa using (Prod.ext_iff.mp he).1.symm) h1'
    · rcases h with rfl | rfl
      · exact ⟨q, mem_plaquetteCorners.mpr (Or.inl rfl), Prod.ext (h1.mpr hq1v) (h2.mpr rfl).symm⟩
      · exact ⟨q + (0, 1), mem_plaquetteCorners.mpr (Or.inr (Or.inr (Or.inl rfl))),
          Prod.ext (by simp [h1.mpr hq1v]) (by simp)⟩
  have h10_mem : q + (1, 0) ∈ torusLayer (Lx := Lx) (Ly := Ly) (m + 1) ↔ q.2.val = m + 1 := by
    rw [mem_torusLayer_lt_iff hmLt]
    simp only [Prod.fst_add, Prod.snd_add, add_zero, Prod.ext_iff, zmod_eq_natCast_iff_val hmLt]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro (⟨_, _, h3 | h3⟩ | ⟨_, h2⟩ | ⟨_, h2⟩)
      · have hx0 : q.1 + 1 ≠ 0 := fun hz ↦ by rw [hz, ZMod.val_zero] at h3; omega
        rw [zmod_val_add_one (by omega : 2 ≤ Lx) hx0] at h3; omega
      · exact h3
      · exact h2
      · exact absurd h2 hq2_0
    · by_cases hx0 : q.1 + 1 = 0
      · exact Or.inr (Or.inl ⟨hx0, h⟩)
      · have := zmod_val_add_one (by omega : 2 ≤ Lx) hx0
        exact Or.inl ⟨by omega, h ▸ le_rfl, Or.inr h⟩
  have h01_mem : q + (0, 1) ∈ torusLayer (Lx := Lx) (Ly := Ly) (m + 1) ↔ q.1.val = m + 1 := by
    rw [mem_torusLayer_lt_iff hmLt]
    simp only [Prod.fst_add, Prod.snd_add, add_zero, Prod.ext_iff, zmod_eq_natCast_iff_val hmLx]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro (⟨_, _, h3 | h3⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
      · exact h3
      · have hy0 : q.2 + 1 ≠ 0 := fun hz ↦ by rw [hz, ZMod.val_zero] at h3; omega
        rw [zmod_val_add_one (by omega : 2 ≤ Ly) hy0] at h3; omega
      · exact absurd h1 hq1_0
      · exact h1
    · by_cases hy0 : q.2 + 1 = 0
      · exact Or.inr (Or.inr ⟨h, hy0⟩)
      · have := zmod_val_add_one (by omega : 2 ≤ Ly) hy0
        exact Or.inl ⟨h ▸ le_rfl, by omega, Or.inl h⟩
  have h11_nmem : q + (1, 1) ∉ torusLayer (Lx := Lx) (Ly := Ly) (m + 1) := by
    rw [mem_torusLayer_lt_iff hmLt]; simp only [Prod.fst_add, Prod.snd_add, Prod.ext_iff]
    have hx' : q.1 + 1 = 0 ∨ m + 2 ≤ (q.1 + 1).val :=
      (zmod_add_one_zero_or_val_ge (by omega : 2 ≤ Lx) hq1_ge).imp_right fun hge ↦ by
        rw [zmod_val_add_one (by omega) (fun hz ↦ by rw [hz, ZMod.val_zero] at hge; omega)]; omega
    have hy' : q.2 + 1 = 0 ∨ m + 2 ≤ (q.2 + 1).val :=
      (zmod_add_one_zero_or_val_ge (by omega : 2 ≤ Ly) hq2_ge).imp_right fun hge ↦ by
        rw [zmod_val_add_one (by omega) (fun hz ↦ by rw [hz, ZMod.val_zero] at hge; omega)]; omega
    rintro (⟨h1, h2, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩)
    · rcases hx' with h | h <;> rcases hy' with h' | h' <;>
        simp [h, h', ZMod.val_zero] at h1 h2; omega
    · rcases hy' with h | h
      · exact zmod_natCast_ne_zero (n := Ly) (by omega) hmLt (h2.symm.trans h)
      · rw [h2, ZMod.val_natCast_of_lt hmLt] at h; omega
    · rcases hx' with h | h
      · exact zmod_natCast_ne_zero (n := Lx) (by omega) hmLx (h1.symm.trans h)
      · rw [h1, ZMod.val_natCast_of_lt hmLx] at h; omega
  have hH_step : cxStaircaseZSet (m + 2) Lx
        (fun k : ℕ ↦ physIdx ((k : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly))) sz =
      if q.2.val = m + 1 then sz.erase (physIdx (q + (1, 0))) else sz := by
    by_cases hq2 : q.2.val = m + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq2 h)]
      have hp := cxStaircaseZSet_pair (by omega)
        (fun k : ℕ ↦ physIdx ((k : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly))) (injOn_moveH m)
        (sz := sz) (r := q.1.val) (by omega) (ZMod.val_lt q.1)
        (fun j hj ↦ by rw [hq_x_mem j hj]; simp [hq2])
      have hq10 : (((q.1.val + 1 : ℕ) : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly)) = q + (1, 0) :=
        Prod.ext (by simp [Nat.cast_add])
          (by simpa using ((zmod_eq_natCast_iff_val hmLt q.2).mpr hq2).symm)
      rw [hp, hq10]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq2)]
      exact cxStaircaseZSet_of_disjoint (by omega) _ (injOn_moveH m)
        (fun j hj ↦ by rw [hq_x_mem j hj]; simp [hq2])
  have hV_step : moveCxZ m sz =
      if q.1.val = m + 1 then
        (if q.2.val = m + 1 then sz.erase (physIdx (q + (1, 0))) else sz).erase
          (physIdx (q + (0, 1)))
      else if q.2.val = m + 1 then sz.erase (physIdx (q + (1, 0))) else sz := by
    rw [moveCxZ_def, hH_step]
    by_cases hq1 : q.1.val = m + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq1 h)]
      have hpair := cxStaircaseZSet_pair (by omega)
        (fun k : ℕ ↦ physIdx (((m + 1 : ℕ) : ZMod Lx), (k : ZMod Ly))) (injOn_moveV m)
        (sz := if q.2.val = m + 1 then sz.erase (physIdx (q + (1, 0))) else sz)
        (r := q.2.val) (by omega) (ZMod.val_lt q.2) fun j hj ↦ by
          by_cases hq2 : q.2.val = m + 1
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq2 h), Finset.mem_erase,
              hq_y_mem j hj, and_iff_right hq1]
            refine ⟨And.right, fun h ↦ ⟨fun he ↦ ?_, h⟩⟩
            have h1x := (Prod.ext_iff.mp (physIdx_inj.mp he)).1
            rw [((zmod_eq_natCast_iff_val hmLx q.1).mpr hq1).symm, Prod.fst_add] at h1x
            exact zmod_add_one_ne_self (by omega : 2 ≤ Lx) q.1 h1x.symm
          · simp only [hq2, ↓reduceIte]; rw [hq_y_mem j hj, and_iff_right hq1]
      have hq01 : (((m + 1 : ℕ) : ZMod Lx), ((q.2.val + 1 : ℕ) : ZMod Ly)) = q + (0, 1) :=
        Prod.ext (by simpa using ((zmod_eq_natCast_iff_val hmLx q.1).mpr hq1).symm)
          (by simp [Nat.cast_add])
      rw [hpair, hq01]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq1)]
      exact cxStaircaseZSet_of_disjoint (by omega) _ (injOn_moveV m) fun j hj ↦ by
        have hne : physIdx (((m + 1 : ℕ) : ZMod Lx), (j : ZMod Ly)) ∉ sz :=
          fun h ↦ hq1 ((hq_y_mem j hj).mp h).1
        by_cases hq2 : q.2.val = m + 1
        · simp only [hq2, ↓reduceIte, Finset.mem_erase]; exact fun h ↦ hne h.2
        · simp only [hq2, ↓reduceIte]; exact hne
  let S : Finset (TorusSite Lx Ly) := torusMoveDirs.filter (fun d ↦ q + d ∉ torusLayer (m + 1))
  have hmcZ : moveCxZ m sz = insert (physIdx q) (S.image (fun d ↦ physIdx (q + d))) := by
    have hmcZ_mem : ∀ k : ExtQubit Lx Ly, k ∈ moveCxZ m sz ↔ k ∈ sz ∧
        (q.2.val = m + 1 → k ≠ physIdx (q + (1, 0))) ∧
        (q.1.val = m + 1 → k ≠ physIdx (q + (0, 1))) := fun k ↦ by
      rw [hV_step]; by_cases hq1 : q.1.val = m + 1 <;> by_cases hq2 : q.2.val = m + 1 <;>
        simp [hq1, hq2, Finset.mem_erase, and_assoc, and_comm]
    ext k; rw [hmcZ_mem, Finset.mem_insert]
    have hx1 := zmod_one_ne_zero'' (by omega : 2 ≤ Lx)
    have hy1 := zmod_one_ne_zero'' (by omega : 2 ≤ Ly)
    refine ⟨?_, ?_⟩
    · rintro ⟨hk, h10, h01⟩; rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
      rcases mem_plaquetteCorners.mp hp with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨by simp [torusMoveDirs_def], mt h10_mem.mp (fun h ↦ h10 h rfl)⟩))
      · exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨by simp [torusMoveDirs_def], mt h01_mem.mp (fun h ↦ h01 h rfl)⟩))
      · exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨by simp [torusMoveDirs_def], h11_nmem⟩))
    · rintro (rfl | hkS)
      · exact ⟨Finset.mem_image_of_mem _ (mem_plaquetteCorners.mpr (Or.inl rfl)),
          fun _ h ↦ hx1 (by simpa using (Prod.ext_iff.mp (physIdx_inj.mp h)).1.symm),
          fun _ h ↦ hy1 (by simpa using (Prod.ext_iff.mp (physIdx_inj.mp h)).2.symm)⟩
      · rcases Finset.mem_image.mp hkS with ⟨d, hd, rfl⟩
        have hd' := Finset.mem_filter.mp hd
        have hds : d = (1, 0) ∨ d = (0, 1) ∨ d = (1, 1) := by
          simpa [torusMoveDirs_def] using hd'.1
        rcases hds with rfl | rfl | rfl
        · exact ⟨Finset.mem_image_of_mem _ (mem_plaquetteCorners.mpr (Or.inr (Or.inl rfl))),
            fun h _ ↦ hd'.2 (h10_mem.mpr h),
            fun _ h ↦ hx1 (by simpa using (Prod.ext_iff.mp (physIdx_inj.mp h)).1)⟩
        · exact ⟨Finset.mem_image_of_mem _
              (mem_plaquetteCorners.mpr (Or.inr (Or.inr (Or.inl rfl)))),
            fun _ h ↦ hx1 (by simpa using (Prod.ext_iff.mp (physIdx_inj.mp h)).1.symm),
            fun h _ ↦ hd'.2 (h01_mem.mpr h)⟩
        · exact ⟨Finset.mem_image_of_mem _
              (mem_plaquetteCorners.mpr (Or.inr (Or.inr (Or.inr rfl)))),
            fun _ h ↦ hy1 (by simpa using (Prod.ext_iff.mp (physIdx_inj.mp h)).2.symm),
            fun _ h ↦ hx1 (by simpa using (Prod.ext_iff.mp (physIdx_inj.mp h)).1.symm)⟩
  have hq_nmemS : physIdx q ∉ S.image (fun d ↦ physIdx (q + d)) := by
    simp only [Finset.mem_image, Finset.mem_filter, physIdx_inj, S]
    rintro ⟨d, hd, heq⟩; exact hd.2 (heq.symm ▸ hqL)
  have hInter :
      ((torusLayer (m + 1)).image physIdx) ∩ symmDiff ∅ (moveCxZ m sz) = {physIdx q} := by
    rw [symmDiff_empty_l, hmcZ]; ext k
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
    refine ⟨?_, by rintro rfl; exact ⟨⟨q, hqL, rfl⟩, Finset.mem_insert_self _ _⟩⟩
    rintro ⟨⟨p, hpL, rfl⟩, h⟩
    simp only [Finset.mem_insert, Finset.mem_image, physIdx_inj, S] at h
    rcases h with rfl | ⟨d, hd, rfl⟩; exacts [rfl, absurd hpL (Finset.mem_filter.mp hd).2]
  have hmoX : moveOutX m ∅ sz = {physIdx q} := by
    rw [moveOutX_def, hcxX, hInter, symmDiff_empty_l]
  have hmHZ : moveHZ m ∅ sz = S.image (fun d ↦ physIdx (q + d)) := by
    rw [moveHZ_def, hcxX, hInter, hmcZ]; ext k
    by_cases hk : k = physIdx q <;> simp [Finset.mem_symmDiff, hk, hq_nmemS]
  have hCz : (torusMoveCzEdges m).filter
      (fun e ↦ e.1 ∈ moveOutX m ∅ sz ∧ e.2 ∈ moveOutX m ∅ sz) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun e he h ↦ by
      simp only [hmoX, Finset.mem_singleton] at h
      exact torusMoveCzEdges_ne m e he (h.1.trans h.2.symm)
  have hfold : symmDiffFold (torusMoveCzEdges (Lx := Lx) (Ly := Ly) m)
      (fun e ↦ symmDiff (if e.1 ∈ moveOutX m ∅ sz then {e.2} else ∅)
        (if e.2 ∈ moveOutX m ∅ sz then {e.1} else ∅)) =
      S.image (fun d ↦ physIdx (q + d)) := by
    have hpd : ∀ {e b}, e ∈ torusMoveCzEdges (Lx := Lx) (Ly := Ly) m →
        b ∈ symmDiff (if e.1 ∈ ({physIdx q} : Finset _) then ({e.2} : Finset _) else ∅)
          (if e.2 ∈ ({physIdx q} : Finset _) then ({e.1} : Finset _) else ∅) →
        ∃ d ∈ S, e = (physIdx q, physIdx (q + d)) ∧ b = physIdx (q + d) := fun {e b} he hb ↦ by
      have he' := torusMoveCzEdges_ne m _ he; rw [torusMoveCzEdges_def] at he
      rcases Finset.mem_image.mp he with ⟨⟨p, d⟩, hpd', rfl⟩
      have hpd'' := Finset.mem_filter.mp hpd'
      rcases (mem_czEdgeFlip_singleton he').mp hb with ⟨h1, rfl⟩ | ⟨h1, _⟩
      · obtain rfl := physIdx_inj.mp h1
        exact ⟨d, Finset.mem_filter.mpr
          ⟨(Finset.mem_product.mp hpd''.1).2, hpd''.2⟩, rfl, rfl⟩
      · exact absurd (physIdx_inj.mp h1 ▸ hqL) hpd''.2
    rw [hmoX]
    refine symmDiffFold_eq_biUnion _ _ _ (fun b e₁ he₁ e₂ he₂ hb₁ hb₂ ↦ ?_) (fun b ↦ ?_)
    · rcases hpd he₁ hb₁ with ⟨_, _, rfl, rfl⟩; rcases hpd he₂ hb₂ with ⟨_, _, rfl, h2⟩
      exact Prod.ext rfl h2
    · simp only [Finset.mem_image, S]; refine ⟨?_, fun ⟨e, he, hb⟩ ↦ ?_⟩
      · rintro ⟨d, hd, rfl⟩; refine ⟨(physIdx q, physIdx (q + d)), ?_, ?_⟩
        · rw [torusMoveCzEdges_def]
          refine Finset.mem_image.mpr ⟨(q, d), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hqL, fun h ↦ ?_⟩, (Finset.mem_filter.mp hd).1⟩,
            (Finset.mem_filter.mp hd).2⟩, rfl⟩
          rw [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h; exacts [hq_not01 h, hq_not10 h]
        · have hne : physIdx (q + d) ≠ physIdx q :=
            fun h ↦ absurd hqL (physIdx_inj.mp h ▸ (Finset.mem_filter.mp hd).2)
          rw [mem_czEdgeFlip_singleton hne.symm]; exact Or.inl ⟨rfl, rfl⟩
      · rcases hpd he hb with ⟨d, hd, _, rfl⟩; exact ⟨d, hd, rfl⟩
  have hres := conjStarAlgAut_uMoveTorus_pauliWord hLxLy hm ∅ sz
    (by rw [hcxX, Finset.inter_empty, Finset.empty_inter]) hCz
    (by simp only [hmoX, Finset.mem_singleton, physIdx_inj]; exact fun h ↦ hq_not10 h.1.symm)
    (by simp only [hmoX, Finset.mem_singleton, physIdx_inj]; exact fun h ↦ hq_not01 h.1.symm)
  have hmOZ : moveOutZ m ∅ sz = ∅ := by
    rw [moveOutZ_def, hmHZ]; dsimp only
    rw [hfold, symmDiff_self, Finset.bot_eq_empty, hmoX]
    have h01' : ((0 : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly)) ≠ q := hq_not01.symm
    have h10' : (((m + 1 : ℕ) : ZMod Lx), (0 : ZMod Ly)) ≠ q := hq_not10.symm
    have h02' : ((0 : ZMod Lx), ((m + 2 : ℕ) : ZMod Ly)) ≠ q :=
      fun h ↦ hq1_0 (Prod.ext_iff.mp h).1.symm
    have h20' : (((m + 2 : ℕ) : ZMod Lx), (0 : ZMod Ly)) ≠ q :=
      fun h ↦ hq2_0 (Prod.ext_iff.mp h).2.symm
    simp only [Finset.mem_singleton, physIdx_inj, h01', h02', h10', h20', ↓reduceIte,
      symmDiff_empty_l]
  rw [pauliXProd_empty, one_mul, ← extBarePlaquette_eq_pauliZProd, hmoX, hmOZ,
    pauliXProd_singleton, pauliZProd_empty, mul_one, ← extX_def] at hres
  exact hres

private lemma uMoveTorus_extBarePlaquette_of_notMem (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    {m : ℕ} (hm : m < Ly - 1) {q : TorusSite Lx Ly} (hq1 : q.1 ≠ 0) (hq2 : q.2 ≠ 0)
    (hqU : q ∉ (torusU (Lx := Lx) (Ly := Ly) (m + 1))) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (uMoveTorus m)
      (extBarePlaquette q) = extBarePlaquette q := by
  have hmLt : m + 1 < Ly := by omega
  have hmLx : m + 1 < Lx := by omega
  have hmin : m + 2 ≤ q.1.val ∧ m + 2 ≤ q.2.val := by
    rw [mem_torusU_iff hLxLy hmLt] at hqU; push Not at hqU
    have := hqU.2.2 hq1 hq2; exact ⟨by omega, by omega⟩
  have hdisj : Disjoint (plaquetteCorners q) (torusLayer (m + 1)) := by
    rw [Finset.disjoint_left]; intro c hc hcL; rw [mem_torusLayer_lt_iff hmLt] at hcL
    have hc1 : c.1 = 0 ∨ m + 2 ≤ c.1.val := by
      rcases mem_plaquetteCorners.mp hc with rfl | rfl | rfl | rfl
      · exact Or.inr hmin.1
      · simp only [Prod.fst_add]; exact zmod_add_one_zero_or_val_ge (by omega : 2 ≤ Lx) hmin.1
      · simp only [Prod.fst_add, add_zero]; exact Or.inr hmin.1
      · simp only [Prod.fst_add]; exact zmod_add_one_zero_or_val_ge (by omega : 2 ≤ Lx) hmin.1
    have hc2 : c.2 = 0 ∨ m + 2 ≤ c.2.val := by
      rcases mem_plaquetteCorners.mp hc with rfl | rfl | rfl | rfl
      · exact Or.inr hmin.2
      · simp only [Prod.snd_add, add_zero]; exact Or.inr hmin.2
      · simp only [Prod.snd_add]; exact zmod_add_one_zero_or_val_ge (by omega : 2 ≤ Ly) hmin.2
      · simp only [Prod.snd_add]; exact zmod_add_one_zero_or_val_ge (by omega : 2 ≤ Ly) hmin.2
    rcases hcL with ⟨h1, h2, _⟩ | rfl | rfl
    · rcases hc1 with h | h <;> rcases hc2 with h' | h'
      · simp [h, ZMod.val_zero] at h1
      · simp [h, ZMod.val_zero] at h1
      · simp [h', ZMod.val_zero] at h2
      · omega
    · rcases hc2 with h2 | h2
      · exact zmod_natCast_ne_zero (n := Ly) (k := m + 1) (by omega) hmLt h2
      · dsimp only at h2; rw [ZMod.val_natCast_of_lt hmLt] at h2; omega
    · rcases hc1 with h1 | h1
      · exact zmod_natCast_ne_zero (n := Lx) (k := m + 1) (by omega) hmLx h1
      · dsimp only at h1; rw [ZMod.val_natCast_of_lt hmLx] at h1; omega
  have h := conjStarAlgAut_uMoveTorus_of_disjoint_Z (Lx := Lx) (Ly := Ly) hLxLy hm hdisj ∅ ∅
  simpa only [Finset.image_empty, Finset.empty_union, Finset.union_empty, pauliXProd_empty,
    one_mul, ← extBarePlaquette_eq_pauliZProd] using h

private lemma disjoint_pair_x0_torusLayer (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) {m : ℕ}
    (hm : m < Ly - 1) {q : TorusSite Lx Ly} (h2 : q.2 = 0) (hgt : m + 2 ≤ q.1.val) :
    Disjoint ({q, q + (1, 0)} : Finset (TorusSite Lx Ly)) (torusLayer (m + 1)) := by
  have hmLt : m + 1 < Ly := by omega
  have hmLx : m + 1 < Lx := by omega
  rw [Finset.disjoint_left]; intro c hc hcL; rw [mem_torusLayer_lt_iff hmLt] at hcL
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  have hc2 : c.2 = 0 := by rcases hc with rfl | rfl <;> simp [h2]
  have hc1 : c.1 = 0 ∨ m + 2 ≤ c.1.val := by
    rcases hc with rfl | rfl
    · exact Or.inr hgt
    · simpa using zmod_add_one_zero_or_val_ge (by omega : 2 ≤ Lx) hgt
  rcases hcL with ⟨_, hc2v, _⟩ | rfl | rfl
  · rw [hc2, ZMod.val_zero] at hc2v; omega
  · exact zmod_natCast_ne_zero (n := Ly) (k := m + 1) (by omega) hmLt hc2
  · rcases hc1 with h0 | hge
    · exact zmod_natCast_ne_zero (n := Lx) (k := m + 1) (by omega) hmLx h0
    · dsimp only at hge; rw [ZMod.val_natCast_of_lt hmLx] at hge; omega

private lemma disjoint_pair_0y_torusLayer (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) {m : ℕ}
    (hm : m < Ly - 1) {q : TorusSite Lx Ly} (h1 : q.1 = 0) (hgt : m + 2 ≤ q.2.val) :
    Disjoint ({q, q + (0, 1)} : Finset (TorusSite Lx Ly)) (torusLayer (m + 1)) := by
  have hmLt : m + 1 < Ly := by omega
  have hmLx : m + 1 < Lx := by omega
  rw [Finset.disjoint_left]; intro c hc hcL; rw [mem_torusLayer_lt_iff hmLt] at hcL
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  have hc1 : c.1 = 0 := by rcases hc with rfl | rfl <;> simp [h1]
  have hc2 : c.2 = 0 ∨ m + 2 ≤ c.2.val := by
    rcases hc with rfl | rfl
    · exact Or.inr hgt
    · simpa using zmod_add_one_zero_or_val_ge (by omega : 2 ≤ Ly) hgt
  rcases hcL with ⟨hc1v, _, _⟩ | rfl | rfl
  · rw [hc1, ZMod.val_zero] at hc1v; omega
  · rcases hc2 with h0 | hge
    · exact zmod_natCast_ne_zero (n := Ly) (k := m + 1) (by omega) hmLt h0
    · dsimp only at hge; rw [ZMod.val_natCast_of_lt hmLt] at hge; omega
  · exact zmod_natCast_ne_zero (n := Lx) (k := m + 1) (by omega) hmLx hc1

private lemma uMoveTorus_extPlaqTarget_step (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) {m : ℕ}
    (hm1 : m < Ly - 1) (q : TorusSite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (uMoveTorus m)
      (moveSeqExtPlaqTarget m q) = moveSeqExtPlaqTarget (m + 1) q := by
  have hmLt : m < Ly := by omega
  have hm1Lt : m + 1 < Ly := by omega
  have hm1Lx : m + 1 < Lx := by omega
  have hfixU : q ∈ torusU m → Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uMoveTorus m) (extX q) = extX q := fun hqU ↦ by
    simpa only [Finset.image_singleton, Finset.image_empty, Finset.union_empty,
      pauliXProd_singleton, pauliZProd_empty, mul_one, ← extX_def] using
      conjStarAlgAut_uMoveTorus_of_subset hLxLy hm1
        (Finset.singleton_subset_iff.mpr hqU) (Finset.empty_subset _) ∅ ∅
  by_cases h00 : q = (0, 0)
  · subst h00; rw [moveSeqExtPlaqTarget_00, moveSeqExtPlaqTarget_00]
    have hdisj : Disjoint ({(0, 0)} : Finset (TorusSite Lx Ly)) (torusLayer (m + 1)) := by
      rw [Finset.disjoint_singleton_left, mem_torusLayer_lt_iff hm1Lt]
      rintro (⟨h, _⟩ | h | h)
      · rw [ZMod.val_zero] at h; omega
      · exact zmod_natCast_ne_zero (n := Ly) (by omega) hm1Lt (Prod.ext_iff.mp h).2.symm
      · exact zmod_natCast_ne_zero (n := Lx) (by omega) hm1Lx (Prod.ext_iff.mp h).1.symm
    rw [map_mul, conjStarAlgAut_uMoveTorus_ancX hLxLy hm1]
    have hZ := conjStarAlgAut_uMoveTorus_of_disjoint_Z hLxLy hm1 hdisj ∅ ∅
    simpa only [Finset.image_singleton, Finset.image_empty, Finset.union_empty, pauliXProd_empty,
      one_mul, pauliZProd_singleton, ← extZ_def] using
      congrArg (ancX ⟨(0, 0), Or.inl rfl⟩ * ·) hZ
  · by_cases h2 : q.2 = 0
    · have hq1 : q.1 ≠ 0 := fun h ↦ h00 (Prod.ext h h2)
      by_cases hle : q.1.val ≤ m
      · rw [moveSeqExtPlaqTarget_x0_le m h00 h2 hle,
          moveSeqExtPlaqTarget_x0_le (m + 1) h00 h2 (by omega), map_mul,
          conjStarAlgAut_uMoveTorus_ancX hLxLy hm1, hfixU (by
            rw [mem_torusU_iff hLxLy hmLt]
            exact Or.inr (Or.inl ⟨h2, (zmod_val_mem_Ico hq1).1, hle⟩))]
      · rw [moveSeqExtPlaqTarget_x0_gt m h00 h2 hle]
        by_cases heq : q.1.val = m + 1
        · rw [moveSeqExtPlaqTarget_x0_le (m + 1) h00 h2 heq.le]
          have hqeq : q = (((m + 1 : ℕ) : ZMod Lx), 0) :=
            Prod.ext ((zmod_eq_natCast_iff_val hm1Lx q.1).mpr heq) h2
          have hq1eq : q + (1, 0) = (((m + 2 : ℕ) : ZMod Lx), 0) := by
            rw [hqeq]; ext <;> simp [Nat.cast_add, add_assoc, one_add_one_eq_two]
          rw [mul_assoc, map_mul, conjStarAlgAut_uMoveTorus_ancX hLxLy hm1, hq1eq]
          conv_lhs => rhs; arg 2; rw [hqeq]
          rw [uMoveTorus_extZ_pair_x0 hLy hLxLy hm1, ← hqeq]
        · rw [moveSeqExtPlaqTarget_x0_gt (m + 1) h00 h2 (by omega)]
          have hdisj := disjoint_pair_x0_torusLayer hLy hLxLy hm1 h2 (by omega)
          have hne : q ≠ q + (1, 0) := fun h' ↦ zmod_one_ne_zero'' (by omega : 2 ≤ Lx)
            (by simpa using (Prod.ext_iff.mp h').1.symm)
          rw [mul_assoc, map_mul, conjStarAlgAut_uMoveTorus_ancX hLxLy hm1]
          have hZ := conjStarAlgAut_uMoveTorus_of_disjoint_Z hLxLy hm1 hdisj ∅ ∅
          simp only [Finset.image_insert, Finset.image_singleton, Finset.image_empty,
            Finset.union_empty, pauliXProd_empty, one_mul, pauliZProd_pair_phys hne] at hZ
          rw [hZ]
    · by_cases h1 : q.1 = 0
      · by_cases hle : q.2.val ≤ m
        · rw [moveSeqExtPlaqTarget_0y_le m h00 h2 h1 hle,
            moveSeqExtPlaqTarget_0y_le (m + 1) h00 h2 h1 (by omega), map_mul,
            conjStarAlgAut_uMoveTorus_ancX hLxLy hm1, hfixU (by
              rw [mem_torusU_iff hLxLy hmLt]
              exact Or.inl ⟨h1, (zmod_val_mem_Ico h2).1, hle⟩)]
        · rw [moveSeqExtPlaqTarget_0y_gt m h00 h2 h1 hle]
          by_cases heq : q.2.val = m + 1
          · rw [moveSeqExtPlaqTarget_0y_le (m + 1) h00 h2 h1 heq.le]
            have hqeq : q = (0, ((m + 1 : ℕ) : ZMod Ly)) :=
              Prod.ext h1 ((zmod_eq_natCast_iff_val hm1Lt q.2).mpr heq)
            have hq1eq : q + (0, 1) = (0, ((m + 2 : ℕ) : ZMod Ly)) := by
              rw [hqeq]; ext <;> simp [Nat.cast_add, add_assoc, one_add_one_eq_two]
            rw [mul_assoc, map_mul, conjStarAlgAut_uMoveTorus_ancX hLxLy hm1, hq1eq]
            conv_lhs => rhs; arg 2; rw [hqeq]
            rw [uMoveTorus_extZ_pair_0y hLy hLxLy hm1, ← hqeq]
          · rw [moveSeqExtPlaqTarget_0y_gt (m + 1) h00 h2 h1 (by omega)]
            have hdisj := disjoint_pair_0y_torusLayer hLy hLxLy hm1 h1 (by omega)
            have hne : q ≠ q + (0, 1) := fun h' ↦ zmod_one_ne_zero'' (by omega : 2 ≤ Ly)
              (by simpa using (Prod.ext_iff.mp h').2.symm)
            rw [mul_assoc, map_mul, conjStarAlgAut_uMoveTorus_ancX hLxLy hm1]
            have hZ := conjStarAlgAut_uMoveTorus_of_disjoint_Z hLxLy hm1 hdisj ∅ ∅
            simp only [Finset.image_insert, Finset.image_singleton, Finset.image_empty,
              Finset.union_empty, pauliXProd_empty, one_mul, pauliZProd_pair_phys hne] at hZ
            rw [hZ]
      · by_cases hU : q ∈ torusU m
        · rw [moveSeqExtPlaqTarget_bulk_mem m h2 h1 hU,
            moveSeqExtPlaqTarget_bulk_mem (m + 1) h2 h1 (torusU_mono (Nat.le_succ m) hU),
            hfixU hU]
        · rw [moveSeqExtPlaqTarget_bulk_notMem m h2 h1 hU]
          by_cases hL : q ∈ torusLayer (m + 1)
          · rw [moveSeqExtPlaqTarget_bulk_mem (m + 1) h2 h1
              (by rw [torusU_succ]; exact Finset.mem_union_right _ hL)]
            exact uMoveTorus_extBarePlaquette_of_mem_layer hLy hLxLy hm1
              (Finset.mem_sdiff.mpr ⟨hL, mt (mem_torusL0 q).mp (by simp [h1, h2])⟩)
          · have hU' : q ∉ torusU (m + 1) := by
              rw [torusU_succ, Finset.mem_union]; rintro (h | h); exacts [hU h, hL h]
            rw [moveSeqExtPlaqTarget_bulk_notMem (m + 1) h2 h1 hU']
            exact uMoveTorus_extBarePlaquette_of_notMem hLy hLxLy hm1 h1 h2 hU'

/-- Exact loop invariant for `uMoveSeq m * uStartTorus` on `extPlaquette q` (`m ≤ Ly - 1`). -/
theorem conjStarAlgAut_uMoveSeq_uStartTorus_extPlaquette (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    {m : ℕ} (hm : m ≤ Ly - 1) (q : TorusSite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uMoveSeq m * uStartTorus) (extPlaquette q) = moveSeqExtPlaqTarget m q := by
  have hLx : 3 ≤ Lx := by omega
  induction m with
  | zero =>
      rw [uMoveSeq_zero, one_mul, conjStarAlgAut_uStartTorus_extPlaquette hLx hLy q]
      by_cases h00 : q = (0, 0)
      · subst h00; rw [dite_eq_left (Or.inl rfl), moveSeqExtPlaqTarget_00]
        simp [flipCzPhysNb_def, extZ_def]
      · by_cases h2 : q.2 = 0
        · have hq1 : q.1 ≠ 0 := fun h ↦ h00 (Prod.ext h h2)
          have hgt : ¬ q.1.val ≤ 0 := by have := (zmod_val_mem_Ico hq1).1; omega
          have hne : q ≠ q + (1, 0) := fun h ↦ zmod_one_ne_zero'' (by omega : 2 ≤ Lx)
            (by simpa using (Prod.ext_iff.mp h).1.symm)
          rw [dite_eq_left (Or.inr h2), moveSeqExtPlaqTarget_x0_gt 0 h00 h2 hgt]
          simp only [flipCzPhysNb_def, h00, h2, ↓reduceIte, Finset.image_insert,
            Finset.image_singleton, pauliZProd_pair_phys hne, mul_assoc]
        · by_cases h1 : q.1 = 0
          · have hgt : ¬ q.2.val ≤ 0 := by have := (zmod_val_mem_Ico h2).1; omega
            have hne : q ≠ q + (0, 1) := fun h ↦ zmod_one_ne_zero'' (by omega : 2 ≤ Ly)
              (by simpa using (Prod.ext_iff.mp h).2.symm)
            rw [dite_eq_left (Or.inl h1), moveSeqExtPlaqTarget_0y_gt 0 h00 h2 h1 hgt]
            simp only [flipCzPhysNb_def, h00, h2, ↓reduceIte, Finset.image_insert,
              Finset.image_singleton, pauliZProd_pair_phys hne, mul_assoc]
          · have hnot : ¬ (q.1 = 0 ∨ q.2 = 0) := by simp [h1, h2]
            rw [dite_eq_right hnot, moveSeqExtPlaqTarget_bulk_notMem 0 h2 h1
              (by simp [torusU_zero])]
  | succ m ih =>
      rw [uMoveSeq_succ, mul_assoc, conjStarAlgAut_mul_apply, ih (by omega)]
      exact uMoveTorus_extPlaqTarget_step hLy hLxLy (by omega) q

private lemma hadamardLayerTorus_Z_to_X (p : TorusSite Lx Ly)
    (hp : p ∈ (torusLayer (Lx := Lx) (Ly := Ly) Ly)) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (hadamardLayerTorus Ly)
      (pauliXProd ∅ * pauliZProd {physIdx p}) = extX p := by
  have hinter : ((torusLayer (Lx := Lx) (Ly := Ly) Ly).image physIdx) ∩ {physIdx p} =
      {physIdx p} :=
    Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hp))
  rw [hadamardLayerTorus_def, conjStarAlgAut_hadamardProd]
  simp_rw [symmDiff_empty_l]; rw [hinter]
  simp only [Finset.inter_empty, Finset.empty_inter, Finset.card_empty, pow_zero, one_smul,
    symmDiff_self, Finset.bot_eq_empty, pauliXProd_singleton, pauliZProd_empty, mul_one,
    ← extX_def]

private lemma uFinalTorus_extZ_00 (hLy : 3 ≤ Ly) (_hLxLy : Ly ≤ Lx) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      uFinalTorus (extZ (0, 0)) = extX (0, 0) := by
  have hcx : Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (cxStaircase (Ly + 1) Lx (fun k ↦ physIdx ((k : ZMod Lx), 0))) (extZ (0, 0)) =
      extZ (0, 0) := by
    by_cases hlt : Lx < Ly + 1
    · rw [cxStaircase_of_lt hlt, map_one]; rfl
    · have hinj : Set.InjOn (fun k : ℕ ↦ physIdx (((k : ZMod Lx), (0 : ZMod Ly))))
          (Set.Icc (Ly + 1 - 1) Lx) := fun _ ha _ hb heq ↦
        zmod_natCast_injOn_Icc (by omega) le_rfl ha hb (Prod.ext_iff.mp (physIdx_inj.mp heq)).1
      have htop : ∀ j ∈ Set.Icc (Ly + 1 - 1) Lx,
          physIdx ((j : ZMod Lx), (0 : ZMod Ly)) ∈ ({physIdx (0, 0)} : Finset _) ↔ j = Lx :=
        fun j hj ↦ by
          rw [Set.mem_Icc] at hj
          simp only [Finset.mem_singleton, physIdx_inj, Prod.ext_iff, and_true]
          refine ⟨fun h ↦ by_contra fun hne ↦
              zmod_natCast_ne_zero (n := Lx) (by omega) (Nat.lt_of_le_of_ne hj.2 hne) h,
            fun h ↦ by rw [h, ZMod.natCast_self]⟩
      rw [show extZ (Lx := Lx) (Ly := Ly) (0, 0) =
          pauliXProd ∅ * pauliZProd {physIdx (0, 0)} by simp [extZ_def],
        conjStarAlgAut_cxStaircase (by omega) _ hinj,
        cxStaircaseXSet_of_disjoint _ (fun _ _ ↦ Finset.notMem_empty _),
        cxStaircaseZSet_singleton_top (by omega) _ hinj htop]
  rw [uFinalTorus_def, conjStarAlgAut_mul_apply, hcx,
    show extZ (Lx := Lx) (Ly := Ly) (0, 0) =
      pauliXProd ∅ * pauliZProd {physIdx (0, 0)} by simp [extZ_def]]
  exact hadamardLayerTorus_Z_to_X (0, 0) (by rw [mem_torusLayer_ge_iff le_rfl]; exact Or.inl rfl)

private lemma uFinalTorus_extZ_pair_x0 (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) {q : TorusSite Lx Ly}
    (h2 : q.2 = 0) (hle : ¬ q.1.val ≤ Ly - 1) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      uFinalTorus (extZ q * extZ (q + (1, 0))) = extX q := by
  have hltLx : Ly ≤ q.1.val ∧ q.1.val < Lx := ⟨by omega, ZMod.val_lt q.1⟩
  have hne : q ≠ q + (1, 0) := fun h ↦ zmod_one_ne_zero'' (by omega : 2 ≤ Lx)
    (by simpa using (Prod.ext_iff.mp h).1.symm)
  have hinj : Set.InjOn (fun k : ℕ ↦ physIdx (((k : ZMod Lx), (0 : ZMod Ly))))
      (Set.Icc (Ly + 1 - 1) Lx) := fun _ ha _ hb heq ↦
    zmod_natCast_injOn_Icc (by omega) le_rfl ha hb (Prod.ext_iff.mp (physIdx_inj.mp heq)).1
  have hpair : cxStaircaseZSet (Ly + 1) Lx (fun k ↦ physIdx ((k : ZMod Lx), 0))
      {physIdx q, physIdx (q + (1, 0))} = {physIdx q} := by
    have hp := cxStaircaseZSet_pair (by omega)
      (fun k ↦ physIdx (((k : ZMod Lx), (0 : ZMod Ly)))) hinj
      (sz := {physIdx q, physIdx (q + (1, 0))}) (r := q.1.val) (by omega) hltLx.2 fun j hj ↦ by
        rw [Set.mem_Icc] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton, physIdx_inj, Prod.ext_iff,
          Prod.fst_add, Prod.snd_add, add_zero, h2, and_true]
        rw [zmod_natCast_eq_iff_val (by omega) ⟨by omega, hj.2⟩ (fun h ↦ by
            rw [h, ZMod.val_zero] at hltLx; omega),
          zmod_natCast_eq_add_one_iff (by omega) ⟨by omega, hj.2⟩ q.1]
    have hq1eq : (((q.1.val + 1 : ℕ) : ZMod Lx), (0 : ZMod Ly)) = q + (1, 0) :=
      Prod.ext (by simp [Nat.cast_add]) (by simp [h2])
    rw [hp, hq1eq, Finset.pair_comm, Finset.erase_insert (by simpa [physIdx_inj] using hne.symm)]
  have hZ : extZ q * extZ (q + (1, 0)) =
      pauliXProd ∅ * pauliZProd {physIdx q, physIdx (q + (1, 0))} := by
    rw [pauliXProd_empty, one_mul, pauliZProd_pair_phys hne]
  rw [uFinalTorus_def, conjStarAlgAut_mul_apply, hZ, conjStarAlgAut_cxStaircase (by omega) _ hinj,
    cxStaircaseXSet_of_disjoint _ (fun _ _ ↦ Finset.notMem_empty _), hpair]
  exact hadamardLayerTorus_Z_to_X q
    (by rw [mem_torusLayer_ge_iff le_rfl]; exact Or.inr ⟨hltLx.1, h2⟩)

/-- Exact final image of `extPlaquette q` under `uBulkTorus * uStartTorus` (`eqn:plaq_terms`). -/
theorem conjStarAlgAut_uBulkTorus_uStartTorus_extPlaquette (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    (q : TorusSite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uBulkTorus * uStartTorus) (extPlaquette q) =
      if h : q.1 = 0 ∨ q.2 = 0 then ancX ⟨q, h⟩ * extX q else extX q := by
  rw [uBulkTorus_def, mul_assoc, conjStarAlgAut_mul_apply,
    conjStarAlgAut_uMoveSeq_uStartTorus_extPlaquette hLy hLxLy le_rfl q]
  have hfix : ∀ {p : TorusSite Lx Ly}, p ∉ torusLayer Ly →
      Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uFinalTorus (extX p) =
        extX p := fun {p} hp ↦ by
    simpa only [Finset.image_singleton, Finset.image_empty, Finset.union_empty,
      pauliXProd_singleton, pauliZProd_empty, mul_one, ← extX_def] using
      conjStarAlgAut_uFinalTorus_of_disjoint (Finset.disjoint_singleton_left.mpr hp)
        (Finset.disjoint_empty_left _) ∅ ∅
  by_cases h00 : q = (0, 0)
  · subst h00; rw [moveSeqExtPlaqTarget_00, dite_eq_left (Or.inl rfl), map_mul,
      conjStarAlgAut_uFinalTorus_ancX, uFinalTorus_extZ_00 hLy hLxLy]
  · by_cases h2 : q.2 = 0
    · rw [dite_eq_left (Or.inr h2)]
      by_cases hle : q.1.val ≤ Ly - 1
      · rw [moveSeqExtPlaqTarget_x0_le (Ly - 1) h00 h2 hle, map_mul,
          conjStarAlgAut_uFinalTorus_ancX, hfix (by
            rw [mem_torusLayer_ge_iff le_rfl]
            rintro (rfl | ⟨hge, _⟩); exacts [h00 rfl, by omega])]
      · rw [moveSeqExtPlaqTarget_x0_gt (Ly - 1) h00 h2 hle, mul_assoc, map_mul,
          conjStarAlgAut_uFinalTorus_ancX, uFinalTorus_extZ_pair_x0 hLy hLxLy h2 hle]
    · by_cases h1 : q.1 = 0
      · have hle : q.2.val ≤ Ly - 1 := by have := ZMod.val_lt q.2; omega
        rw [moveSeqExtPlaqTarget_0y_le (Ly - 1) h00 h2 h1 hle, dite_eq_left (Or.inl h1), map_mul,
          conjStarAlgAut_uFinalTorus_ancX, hfix (by
            rw [mem_torusLayer_ge_iff le_rfl]; rintro (rfl | ⟨_, hq2⟩); exacts [h00 rfl, h2 hq2])]
      · have hU : q ∈ torusU (Ly - 1) := by
          rw [mem_torusU_iff hLxLy (by omega)]
          exact Or.inr (Or.inr ⟨h1, h2, by have := ZMod.val_lt q.2; omega⟩)
        rw [moveSeqExtPlaqTarget_bulk_mem (Ly - 1) h2 h1 hU, dite_eq_right (by simp [h1, h2]),
          hfix (by
            rw [mem_torusLayer_ge_iff le_rfl]; rintro (rfl | ⟨_, hq2⟩); exacts [h1 rfl, h2 hq2])]

end PlaquetteSweepInvariant

end Papers.arxiv_2512_21436
