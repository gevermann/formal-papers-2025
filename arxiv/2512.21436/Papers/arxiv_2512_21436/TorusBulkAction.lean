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

public import Papers.arxiv_2512_21436.TorusBulkSweep

/-!
# Bulk Physical-X Sweep on the Torus

Completes the bulk physical-$X$ sweep conjugation analysis on `extSpace Lx Ly` under standard Lean
axioms:

- **Physical-$X$ sweep invariant**: defines `moveSeqExtXTarget m q`, proves the inductive
  invariant `conjStarAlgAut_uMoveSeq_extX` (`0 ≤ m ≤ Ly - 1`), and deduces the full bulk-sweep
  images `conjStarAlgAut_uBulkTorus_extX` and `conjStarAlgAut_uBulkTorus_uStartTorus_extX`.
-/

public section

open QuantumInformation

namespace Papers.arxiv_2512_21436

section LocalHelpers

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

private lemma zmod_one_ne {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  simpa using zmod_natCast_ne_zero (n := n) (k := 1) le_rfl (by omega)

private lemma zmod_eq_natCast_iff_val {n : ℕ} [NeZero n] {k : ℕ} (hk : k < n) (a : ZMod n) :
    a = (k : ZMod n) ↔ a.val = k :=
  ⟨fun h ↦ h ▸ ZMod.val_natCast_of_lt hk, fun h ↦ by rw [← ZMod.natCast_zmod_val a, h]⟩

private lemma zmod_sub_one_val {n : ℕ} [NeZero n] {a : ZMod n} (ha : a ≠ 0) :
    (a - 1).val = a.val - 1 := by
  have h := zmod_val_mem_Ico ha
  conv_lhs => rw [← ZMod.natCast_zmod_val a, show a.val = (a.val - 1) + 1 by omega]
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ZMod.val_natCast_of_lt (by omega)]

private lemma zmod_neg_one_val {n : ℕ} (hn : 1 ≤ n) : (-1 : ZMod n).val = n - 1 := by
  have h : (-1 : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_sub hn, ZMod.natCast_self, zero_sub, Nat.cast_one]
  rw [h, ZMod.val_natCast_of_lt (by omega)]

private lemma zmod_val_le_of_eq_or_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) {a b : ZMod n}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a = b ∨ a = b + 1) : b.val ≤ a.val := by
  rcases hab with rfl | rfl
  · exact le_rfl
  · rw [zmod_val_add_one hn ha]; exact Nat.le_succ _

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

omit [NeZero Lx] [NeZero Ly] in
private lemma mem_plaquetteCorners_sub {p q : TorusSite Lx Ly} :
    p ∈ plaquetteCorners (q - (1, 1)) ↔
      p = q - (1, 1) ∨ p = q - (0, 1) ∨ p = q - (1, 0) ∨ p = q := by
  rw [mem_plaquetteCorners]
  have h1 : q - ((1 : ZMod Lx), (1 : ZMod Ly)) + (1, 0) = q - (0, 1) := by
    ext <;> simp [sub_eq_add_neg, add_assoc]
  have h2 : q - ((1 : ZMod Lx), (1 : ZMod Ly)) + (0, 1) = q - (1, 0) := by
    ext <;> simp [sub_eq_add_neg, add_assoc]
  have h3 : q - ((1 : ZMod Lx), (1 : ZMod Ly)) + (1, 1) = q := by ext <;> simp
  rw [h1, h2, h3]

omit [NeZero Lx] [NeZero Ly] in
private lemma eq_or_add_one_of_mem_plaquetteCorners_sub {p q : TorusSite Lx Ly}
    (hp : p ∈ plaquetteCorners (q - (1, 1))) :
    (q.1 = p.1 ∨ q.1 = p.1 + 1) ∧ (q.2 = p.2 ∨ q.2 = p.2 + 1) := by
  rcases mem_plaquetteCorners_sub.mp hp with rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

private lemma torusU_one : (torusU (Lx := Lx) (Ly := Ly) 1) = torusLayer 1 := by
  rw [torusU_succ, torusU_zero, Finset.empty_union]

private lemma image_physIdx_eq_singleton {q : TorusSite Lx Ly} {S : Finset (TorusSite Lx Ly)}
    (hq : q ∈ S) (hmem : ∀ p ∈ S, p = q) :
    ({physIdx q} : Finset (ExtQubit Lx Ly)) = S.image physIdx := by
  ext k; simp only [Finset.mem_singleton, Finset.mem_image]
  exact ⟨fun h ↦ ⟨q, hq, h.symm⟩, fun ⟨p, hp, hpe⟩ ↦ hpe.symm.trans (congrArg physIdx (hmem p hp))⟩

private lemma image_physIdx_eq_pair {q r : TorusSite Lx Ly} {S : Finset (TorusSite Lx Ly)}
    (hq : q ∈ S) (hr : r ∈ S) (hmem : ∀ p ∈ S, p = q ∨ p = r) :
    ({physIdx q, physIdx r} : Finset (ExtQubit Lx Ly)) = S.image physIdx := by
  ext k; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
  refine ⟨fun h ↦ ?_, fun ⟨p, hp, hpe⟩ ↦
    (hmem p hp).imp (fun e ↦ hpe.symm.trans (congrArg physIdx e))
      (fun e ↦ hpe.symm.trans (congrArg physIdx e))⟩
  rcases h with rfl | rfl; exacts [⟨q, hq, rfl⟩, ⟨r, hr, rfl⟩]

private lemma pauliZProd_pair_phys' {a b : TorusSite Lx Ly} (hab : a ≠ b) :
    pauliZProd ({physIdx a, physIdx b} : Finset (ExtQubit Lx Ly)) = extZ a * extZ b := by
  rw [pauliZProd_insert_notMem (by simpa [physIdx_inj] using hab), pauliZProd_singleton,
    extZ_def, extZ_def]

private lemma pauliZProd_pair_anc {a b : BoundarySite Lx Ly} (hab : a ≠ b) :
    pauliZProd ({ancIdx a, ancIdx b} : Finset (ExtQubit Lx Ly)) = ancZ a * ancZ b := by
  rw [pauliZProd_insert_notMem (by simpa [ancIdx_inj] using hab), pauliZProd_singleton,
    ancZ_def, ancZ_def]

private lemma conjStarAlgAut_uFinalTorus_of_disjoint_Z {szP : Finset (TorusSite Lx Ly)}
    (hzL : Disjoint szP (torusLayer Ly)) (szA : Finset (BoundarySite Lx Ly)) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uFinalTorus
      (pauliZProd (szP.image physIdx ∪ szA.image ancIdx)) =
      pauliZProd (szP.image physIdx ∪ szA.image ancIdx) := by
  classical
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
      (pauliXProd ∅ * pauliZProd sz) = pauliXProd ∅ * pauliZProd sz := by
    by_cases hlt : Lx < Ly + 1
    · rw [cxStaircase_of_lt hlt, map_one]; rfl
    · have hinj : Set.InjOn (fun k : ℕ ↦ physIdx (((k : ZMod Lx), (0 : ZMod Ly))))
          (Set.Icc (Ly + 1 - 1) Lx) := fun _ ha _ hb heq ↦
        zmod_natCast_injOn_Icc (by omega) le_rfl ha hb (Prod.ext_iff.mp (physIdx_inj.mp heq)).1
      rw [conjStarAlgAut_cxStaircase (by omega) _ hinj,
        cxStaircaseXSet_of_disjoint _ (fun _ _ ↦ Finset.notMem_empty _),
        cxStaircaseZSet_of_disjoint (by omega) _ hinj (fun j hj ↦ physIdx_notMem_of_disjoint hzL
          (hmemLy j ⟨by have := hj.1; omega, hj.2⟩))]
  have hInter : ((torusLayer Ly).image physIdx) ∩ symmDiff ∅ sz = ∅ := by
    rw [symmDiff_empty_l]
    exact Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hk).1 with ⟨q, hqL, rfl⟩
      exact physIdx_notMem_of_disjoint hzL hqL (Finset.mem_inter.mp hk).2
  have hres : Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uFinalTorus
      (pauliXProd ∅ * pauliZProd sz) = pauliXProd ∅ * pauliZProd sz := by
    rw [uFinalTorus_def, conjStarAlgAut_mul_apply, hcx, hadamardLayerTorus_def,
      conjStarAlgAut_hadamardProd, Finset.inter_empty, Finset.empty_inter, Finset.card_empty,
      pow_zero, one_smul, hInter, symmDiff_empty_r, symmDiff_empty_r]
  simpa only [pauliXProd_empty, one_mul] using hres

end LocalHelpers

section TearHamiltonians

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

/-- Repaired tear Hamiltonian $H^m_{\mathrm{tears}}$ after $m$ movement steps ($1 \le m \le L_y$).
SM Eq. `eqn:tear_terms` (`NEW-PRL.tex` L2627–2628) omits the overall $g^{-1}$ prefactor and writes
$\sum_{k=1}^{m} (X_{k,0}\sigma^x_{k,0} + X_{0,k}\sigma^x_{0,k}) +
\delta_{m,L_y}\sum_{k=L_y}^{L_x-1} X_{k,0}\sigma^x_{k,0}$, which at $m = L_y$ double-counts
$X_{L_y, 0}\sigma^x_{L_y, 0}$ (at $k = L_y$ in both sums) when $L_x > L_y$, and double-counts
$X_{0, 0}\sigma^x_{0, 0}$ via $(L_x, 0) \equiv (0, L_y) \equiv (0, 0)$ when $L_x = L_y$. Restricting
the symmetric pair sum to $1 \le k \le \min(m, L_y - 1)$ and separating the $(0, 0)$ corner tear
together with $L_y \le k < L_x$ at $m = L_y$ yields the exact tear sum along $L_0$. -/
noncomputable def torusTearHam (m : ℕ) (g : ℝ) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  (∑ k ∈ Finset.Icc 1 (min m (Ly - 1)),
    ((g⁻¹ : ℂ) • (ancX ⟨((k : ZMod Lx), 0), Or.inr rfl⟩ * extX ((k : ZMod Lx), 0)) +
     (g⁻¹ : ℂ) • (ancX ⟨(0, (k : ZMod Ly)), Or.inl rfl⟩ * extX (0, (k : ZMod Ly))))) +
  if m = Ly then
    (g⁻¹ : ℂ) • (ancX ⟨(0, 0), Or.inl rfl⟩ * extX (0, 0)) +
    ∑ k ∈ Finset.Ico Ly Lx,
      (g⁻¹ : ℂ) • (ancX ⟨((k : ZMod Lx), 0), Or.inr rfl⟩ * extX ((k : ZMod Lx), 0))
  else 0

lemma torusTearHam_def (m : ℕ) (g : ℝ) :
    torusTearHam (Lx := Lx) (Ly := Ly) m g =
      (∑ k ∈ Finset.Icc 1 (min m (Ly - 1)),
        ((g⁻¹ : ℂ) • (ancX ⟨((k : ZMod Lx), 0), Or.inr rfl⟩ * extX ((k : ZMod Lx), 0)) +
         (g⁻¹ : ℂ) • (ancX ⟨(0, (k : ZMod Ly)), Or.inl rfl⟩ * extX (0, (k : ZMod Ly))))) +
      if m = Ly then
        (g⁻¹ : ℂ) • (ancX ⟨(0, 0), Or.inl rfl⟩ * extX (0, 0)) +
        ∑ k ∈ Finset.Ico Ly Lx,
          (g⁻¹ : ℂ) • (ancX ⟨((k : ZMod Lx), 0), Or.inr rfl⟩ * extX ((k : ZMod Lx), 0))
      else 0 := by rfl

lemma torusTearHam_one (hLy : 3 ≤ Ly) (g : ℝ) :
    torusTearHam (Lx := Lx) (Ly := Ly) 1 g =
      (g⁻¹ : ℂ) • (ancX ⟨(1, 0), Or.inr rfl⟩ * extX (1, 0)) +
      (g⁻¹ : ℂ) • (ancX ⟨(0, 1), Or.inl rfl⟩ * extX (0, 1)) := by
  rw [torusTearHam_def, ite_eq_right_iff.mpr (by omega), add_zero,
    show min 1 (Ly - 1) = 1 by omega, Finset.Icc_self, Finset.sum_singleton]
  simp

end TearHamiltonians

section PhysicalXSweepInvariant

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

/-- Loop-invariant target for `Unitary.conjStarAlgAut ... (uMoveSeq m) (extX q)` (`m ≤ Ly - 1`). -/
noncomputable def moveSeqExtXTarget (m : ℕ) (q : TorusSite Lx Ly) :
    extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  if q ∈ torusU m then
    pauliZProd
      (((plaquetteCorners (q - (1, 1)) \ (startCzAncNb q).image Subtype.val)).image physIdx)
  else
    extX q * pauliZProd ((plaquetteCorners (q - (1, 1)) ∩ torusU m).image physIdx)

lemma moveSeqExtXTarget_def (m : ℕ) (q : TorusSite Lx Ly) :
    moveSeqExtXTarget (Lx := Lx) (Ly := Ly) m q =
      if q ∈ torusU m then
        pauliZProd
          (((plaquetteCorners (q - (1, 1)) \ (startCzAncNb q).image Subtype.val)).image physIdx)
      else
        extX q * pauliZProd ((plaquetteCorners (q - (1, 1)) ∩ torusU m).image physIdx) := by rfl

private lemma moveSeqExtXTarget_mem {m : ℕ} {q : TorusSite Lx Ly} (hq : q ∈ torusU m) :
    moveSeqExtXTarget (Lx := Lx) (Ly := Ly) m q =
      pauliZProd
        (((plaquetteCorners (q - (1, 1)) \ (startCzAncNb q).image Subtype.val)).image physIdx) :=
  ite_eq_left_iff.mpr (fun h ↦ absurd hq h)

private lemma moveSeqExtXTarget_notMem {m : ℕ} {q : TorusSite Lx Ly} (hq : q ∉ torusU m) :
    moveSeqExtXTarget (Lx := Lx) (Ly := Ly) m q =
      extX q * pauliZProd ((plaquetteCorners (q - (1, 1)) ∩ torusU m).image physIdx) :=
  ite_eq_right_iff.mpr (fun h ↦ absurd h hq)

private lemma q_notMem_startCzAncNb_image (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (q : TorusSite Lx Ly) :
    q ∉ (startCzAncNb (Lx := Lx) (Ly := Ly) q).image Subtype.val := by
  have hx1 : (1 : ZMod Lx) ≠ 0 := zmod_one_ne (by omega)
  have hy1 : (1 : ZMod Ly) ≠ 0 := zmod_one_ne (by omega)
  simp only [Finset.mem_image, startCzAncNb_def, Finset.mem_filter]
  rintro ⟨⟨s, hs⟩, ⟨_, hqs⟩, rfl⟩
  simp only [startCzPhysNb_def] at hqs
  split_ifs at hqs with hs0 hy0
  · simp only [Finset.mem_insert, Finset.mem_singleton, hs0, Prod.ext_iff] at hqs
    rcases hqs with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · exact hx1 h.symm
    · exact hy1 h.symm
    · exact hx1 h.symm
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hqs
    rcases hqs with ⟨_, h⟩ | ⟨_, h⟩ <;> exact hy1 (h.symm.trans hy0)
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hqs
    have hx0 : s.1 = 0 := hs.resolve_right hy0
    rcases hqs with ⟨h, _⟩ | ⟨h, _⟩ <;> exact hx1 (h.symm.trans hx0)

private lemma mem_startCzAncNb_of_boundary {p q : TorusSite Lx Ly}
    (hp : p.1 = 0 ∨ p.2 = 0) (hmem : q ∈ startCzPhysNb ⟨p, hp⟩) :
    p ∈ (startCzAncNb (Lx := Lx) (Ly := Ly) q).image Subtype.val :=
  Finset.mem_image.mpr ⟨⟨p, hp⟩, by simp [startCzAncNb_def, hmem], rfl⟩

private lemma mem_startCzAncNb_of_x1_sub {q : TorusSite Lx Ly} (hq1 : q.1 = 1) :
    (0, q.2 - 1) ∈ (startCzAncNb (Lx := Lx) (Ly := Ly) q).image Subtype.val := by
  by_cases hq2 : q.2 = 1
  · rw [show q = (1, 1) from Prod.ext hq1 hq2,
      show ((0 : ZMod Lx), (1 : ZMod Ly) - 1) = (0, 0) by simp]
    exact mem_startCzAncNb_of_boundary (Or.inl rfl) (by simp [startCzPhysNb_def])
  · have hne2 : q.2 - 1 ≠ 0 := sub_ne_zero.mpr hq2
    have hne : ((0 : ZMod Lx), q.2 - 1) ≠ (0, 0) := fun h ↦ hne2 (Prod.ext_iff.mp h).2
    exact mem_startCzAncNb_of_boundary (Or.inl rfl) (by
      simp only [startCzPhysNb_def, hne, hne2, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr (Prod.ext hq1 (by simp)))

private lemma mem_startCzAncNb_of_y1_sub {q : TorusSite Lx Ly} (hq2 : q.2 = 1) :
    (q.1 - 1, 0) ∈ (startCzAncNb (Lx := Lx) (Ly := Ly) q).image Subtype.val := by
  by_cases hq1 : q.1 = 1
  · rw [show q = (1, 1) from Prod.ext hq1 hq2,
      show ((1 : ZMod Lx) - 1, (0 : ZMod Ly)) = (0, 0) by simp]
    exact mem_startCzAncNb_of_boundary (Or.inr rfl) (by simp [startCzPhysNb_def])
  · have hne1 : q.1 - 1 ≠ 0 := sub_ne_zero.mpr hq1
    have hne : (q.1 - 1, (0 : ZMod Ly)) ≠ (0, 0) := fun h ↦ hne1 (Prod.ext_iff.mp h).1
    exact mem_startCzAncNb_of_boundary (Or.inr rfl) (by
      simp only [startCzPhysNb_def, hne, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr (Prod.ext (by simp) hq2))

private lemma mem_startCzAncNb_of_y1_self {q : TorusSite Lx Ly} (hq2 : q.2 = 1) :
    (q.1, 0) ∈ (startCzAncNb (Lx := Lx) (Ly := Ly) q).image Subtype.val := by
  by_cases hq1 : q.1 = 0
  · rw [show q = (0, 1) from Prod.ext hq1 hq2]
    exact mem_startCzAncNb_of_boundary (Or.inr rfl) (by simp [startCzPhysNb_def])
  · exact mem_startCzAncNb_of_boundary (Or.inr rfl) (by
      simp only [startCzPhysNb_def, show (q.1, (0 : ZMod Ly)) ≠ (0, 0) from
        fun h ↦ hq1 (Prod.ext_iff.mp h).1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl (Prod.ext rfl hq2))

private lemma mem_startCzAncNb_of_x1_self {q : TorusSite Lx Ly} (hq1 : q.1 = 1) :
    (0, q.2) ∈ (startCzAncNb (Lx := Lx) (Ly := Ly) q).image Subtype.val := by
  by_cases hq2 : q.2 = 0
  · rw [show q = (1, 0) from Prod.ext hq1 hq2]
    exact mem_startCzAncNb_of_boundary (Or.inl rfl) (by simp [startCzPhysNb_def])
  · exact mem_startCzAncNb_of_boundary (Or.inl rfl) (by
      simp only [startCzPhysNb_def, show ((0 : ZMod Lx), q.2) ≠ (0, 0) from
        fun h ↦ hq2 (Prod.ext_iff.mp h).2, hq2, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl (Prod.ext hq1 rfl))

private lemma notMem_startCzAncNb_boundary {p q : TorusSite Lx Ly} (hq0 : q ≠ (0, 0))
    (hpP : p ∈ plaquetteCorners (q - (1, 1)))
    (hpN : p ∉ (startCzAncNb (Lx := Lx) (Ly := Ly) q).image Subtype.val) :
    p ≠ (0, 0) ∧ (p.2 = 0 → q.2 ≠ 1) ∧ (p.1 = 0 → q.1 ≠ 1) := by
  obtain ⟨hqx, hqy⟩ := eq_or_add_one_of_mem_plaquetteCorners_sub hpP
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; apply hpN (mem_startCzAncNb_of_boundary (p := (0, 0)) (Or.inl rfl) ?_)
    simp only [startCzPhysNb_def, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
    rcases hqx with h1 | h1 <;> rcases hqy with h2 | h2
    · exact absurd (Prod.ext h1 h2) hq0
    · right; left; exact Prod.ext h1 (by simpa using h2)
    · left; exact Prod.ext (by simpa using h1) h2
    · right; right; exact Prod.ext (by simpa using h1) (by simpa using h2)
  · intro hp2 hq2; apply hpN
    rw [hp2] at hqy; rcases hqx with h1 | h1
    · rw [show p = (q.1, 0) from Prod.ext h1.symm hp2]; exact mem_startCzAncNb_of_y1_self hq2
    · have hp1 : p.1 = q.1 - 1 := eq_sub_of_add_eq h1.symm
      rw [show p = (q.1 - 1, 0) from Prod.ext hp1 hp2]; exact mem_startCzAncNb_of_y1_sub hq2
  · intro hp1 hq1; apply hpN
    rw [hp1] at hqx; rcases hqy with h2 | h2
    · rw [show p = (0, q.2) from Prod.ext hp1 h2.symm]; exact mem_startCzAncNb_of_x1_self hq1
    · have hp2 : p.2 = q.2 - 1 := eq_sub_of_add_eq h2.symm
      rw [show p = (0, q.2 - 1) from Prod.ext hp1 hp2]; exact mem_startCzAncNb_of_x1_sub hq1

private lemma plaquetteCorners_sdiff_startCzAncNb_subset_torusU (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    {m : ℕ} (hm : m < Ly) {q : TorusSite Lx Ly} (hq : q ∈ torusU m) :
    plaquetteCorners (q - (1, 1)) \ (startCzAncNb q).image Subtype.val ⊆ torusU m := by
  have hLx : 3 ≤ Lx := by omega
  intro p hp; rw [Finset.mem_sdiff] at hp; rcases hp with ⟨hpP, hpN⟩
  obtain ⟨hqx, hqy⟩ := eq_or_add_one_of_mem_plaquetteCorners_sub hpP
  have hq' := (mem_torusU_iff hLxLy hm q).mp hq
  have hq0 : q ≠ (0, 0) := by
    rintro rfl
    rcases hq' with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ <;> [simp at h; simp at h; exact h rfl]
  obtain ⟨hp0, hpy, hpx⟩ := notMem_startCzAncNb_boundary hq0 hpP hpN
  rw [mem_torusU_iff hLxLy hm]
  by_cases hp1 : p.1 = 0
  · have hp2 : p.2 ≠ 0 := fun h ↦ hp0 (Prod.ext hp1 h)
    have hq1 : q.1 = 0 := by
      rw [hp1, zero_add] at hqx; exact hqx.resolve_right (hpx hp1)
    rcases hq' with ⟨_, h21, h2m⟩ | ⟨hq2, _, _⟩ | ⟨h1ne, _⟩
    · refine Or.inl ⟨hp1, (zmod_val_mem_Ico hp2).1, ?_⟩
      exact (zmod_val_le_of_eq_or_add_one (by omega) (fun h ↦ by simp [h] at h21) hp2 hqy).trans h2m
    · exact absurd (Prod.ext hq1 hq2) hq0
    · exact absurd hq1 h1ne
  · by_cases hp2 : p.2 = 0
    · have hq2 : q.2 = 0 := by
        rw [hp2, zero_add] at hqy; exact hqy.resolve_right (hpy hp2)
      rcases hq' with ⟨hq1, _, _⟩ | ⟨_, h11, h1m⟩ | ⟨_, h2ne, _⟩
      · exact absurd (Prod.ext hq1 hq2) hq0
      · refine Or.inr (Or.inl ⟨hp2, (zmod_val_mem_Ico hp1).1, ?_⟩)
        exact (zmod_val_le_of_eq_or_add_one (by omega)
          (fun h ↦ by simp [h] at h11) hp1 hqx).trans h1m
      · exact absurd hq2 h2ne
    · refine Or.inr (Or.inr ⟨hp1, hp2, ?_⟩)
      rcases hq' with ⟨_, h21, h2m⟩ | ⟨_, h11, h1m⟩ | ⟨h1ne, h2ne, hmin⟩
      · exact (min_le_right _ _).trans ((zmod_val_le_of_eq_or_add_one (by omega)
          (fun h ↦ by simp [h] at h21) hp2 hqy).trans h2m)
      · exact (min_le_left _ _).trans ((zmod_val_le_of_eq_or_add_one (by omega)
          (fun h ↦ by simp [h] at h11) hp1 hqx).trans h1m)
      · have h1 := zmod_val_le_of_eq_or_add_one (by omega) h1ne hp1 hqx
        have h2 := zmod_val_le_of_eq_or_add_one (by omega) h2ne hp2 hqy; omega

private lemma startCzAncNb_eq_empty_of_mem_torusLayer_ge2 (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    {m : ℕ} (hm1 : 1 ≤ m) (hmLt : m + 1 < Ly) {q : TorusSite Lx Ly}
    (hq : q ∈ (torusLayer (Lx := Lx) (Ly := Ly) (m + 1))) : startCzAncNb q = ∅ := by
  have hLx : 3 ≤ Lx := by omega
  rw [mem_torusLayer_lt_iff hmLt] at hq
  rcases hq with ⟨h1, h2, _⟩ | rfl | rfl
  · exact startCzAncNb_bulk
      (fun h ↦ by rw [h, ZMod.val_zero] at h1; omega)
      (fun h ↦ by rw [h, ZMod.val_one'' (by omega)] at h1; omega)
      (fun h ↦ by rw [h, ZMod.val_zero] at h2; omega)
      (fun h ↦ by rw [h, ZMod.val_one'' (by omega)] at h2; omega)
  · exact startCzAncNb_0y hLx hLy (zmod_natCast_ne_zero (by omega) hmLt) fun h ↦ by
      have hv := congr_arg ZMod.val h
      rw [ZMod.val_natCast_of_lt hmLt, ZMod.val_one'' (by omega)] at hv; omega
  · exact startCzAncNb_x0 hLx hLy (zmod_natCast_ne_zero (by omega) (by omega)) fun h ↦ by
      have hv := congr_arg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_one'' (by omega)] at hv; omega

private lemma startCzAncNb_eq_empty_of_mem_torusLayer_top (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    {q : TorusSite Lx Ly} (hq : q ∈ (torusLayer (Lx := Lx) (Ly := Ly) Ly)) :
    startCzAncNb q = ∅ := by
  have hLx : 3 ≤ Lx := by omega
  rw [mem_torusLayer_ge_iff le_rfl] at hq
  rcases hq with rfl | ⟨hge, hq2⟩
  · exact startCzAncNb_00 hLx hLy
  · rw [show q = (q.1, 0) from Prod.ext rfl hq2]
    exact startCzAncNb_x0 hLx hLy (fun h ↦ by rw [h, ZMod.val_zero] at hge; omega)
      (fun h ↦ by rw [h, ZMod.val_one'' (by omega)] at hge; omega)

private lemma plaquetteCorners_sub_subset_torusU_succ (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    {m : ℕ} (hm1 : 1 ≤ m) (hmLt : m + 1 < Ly) {q : TorusSite Lx Ly}
    (hq : q ∈ (torusLayer (Lx := Lx) (Ly := Ly) (m + 1))) :
    plaquetteCorners (q - (1, 1)) ⊆ torusU (m + 1) := by
  intro p hp; obtain ⟨hqx, hqy⟩ := eq_or_add_one_of_mem_plaquetteCorners_sub hp
  rw [mem_torusLayer_lt_iff hmLt] at hq; rw [mem_torusU_iff hLxLy hmLt]
  have h1m : m + 1 ≤ Lx := by omega
  rcases hq with ⟨h1, h2, _⟩ | rfl | rfl
  · have hq0x : q.1 ≠ 0 := fun h ↦ by rw [h, ZMod.val_zero] at h1; omega
    have hq0y : q.2 ≠ 0 := fun h ↦ by rw [h, ZMod.val_zero] at h2; omega
    have hp0x : p.1 ≠ 0 := fun h ↦ by
      rcases hqx with hq1 | hq1
      · exact hq0x (hq1.trans h)
      · rw [hq1, h, zero_add, ZMod.val_one'' (by omega)] at h1; omega
    have hp0y : p.2 ≠ 0 := fun h ↦ by
      rcases hqy with hq2 | hq2
      · exact hq0y (hq2.trans h)
      · rw [hq2, h, zero_add, ZMod.val_one'' (by omega)] at h2; omega
    have hx := zmod_val_le_of_eq_or_add_one (by omega) hq0x hp0x hqx
    have hy := zmod_val_le_of_eq_or_add_one (by omega) hq0y hp0y hqy
    exact Or.inr (Or.inr ⟨hp0x, hp0y, by omega⟩)
  · have hq2 : (((m + 1 : ℕ) : ZMod Ly)) ≠ 0 := zmod_natCast_ne_zero (by omega) hmLt
    have hp0y : p.2 ≠ 0 := fun h ↦ by
      rcases hqy with h' | h'
      · exact hq2 (h'.trans h)
      · have hv := congr_arg ZMod.val h'
        rw [h, zero_add, ZMod.val_natCast_of_lt hmLt, ZMod.val_one'' (by omega)] at hv; omega
    have hy := zmod_val_le_of_eq_or_add_one (by omega) hq2 hp0y hqy
    rw [ZMod.val_natCast_of_lt hmLt] at hy
    by_cases hp1 : p.1 = 0
    · exact Or.inl ⟨hp1, (zmod_val_mem_Ico hp0y).1, hy⟩
    · exact Or.inr (Or.inr ⟨hp1, hp0y, (min_le_right _ _).trans hy⟩)
  · have hq1 : (((m + 1 : ℕ) : ZMod Lx)) ≠ 0 := zmod_natCast_ne_zero (by omega) (by omega)
    have hp0x : p.1 ≠ 0 := fun h ↦ by
      rcases hqx with h' | h'
      · exact hq1 (h'.trans h)
      · have hv := congr_arg ZMod.val h'
        rw [h, zero_add, ZMod.val_natCast_of_lt (by omega : m + 1 < Lx),
          ZMod.val_one'' (by omega)] at hv; omega
    have hx := zmod_val_le_of_eq_or_add_one (by omega) hq1 hp0x hqx
    rw [ZMod.val_natCast_of_lt (by omega : m + 1 < Lx)] at hx
    by_cases hp2 : p.2 = 0
    · exact Or.inr (Or.inl ⟨hp2, (zmod_val_mem_Ico hp0x).1, hx⟩)
    · exact Or.inr (Or.inr ⟨hp0x, hp2, (min_le_left _ _).trans hx⟩)

private lemma notMem_T_sub11 (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) {m : ℕ} (hm : m < Ly - 1)
    {q : TorusSite Lx Ly} (hq : q ∈ torusLayer (Lx := Lx) (Ly := Ly) (m + 1)) :
    q - (1, 1) ∉ (plaquetteCorners (q - (1, 1)) \ (startCzAncNb q).image Subtype.val) ∩
      torusLayer (m + 1) := by
  have hmLt : m + 1 < Ly := by omega
  have hmLx : m + 1 < Lx := by omega
  intro h; rcases Finset.mem_inter.mp h with ⟨hS, hL⟩; have hN := (Finset.mem_sdiff.mp hS).2
  have h12 : q.1 = ((m + 1 : ℕ) : ZMod Lx) ∨ q.2 = ((m + 1 : ℕ) : ZMod Ly) := by
    rw [mem_torusLayer_lt_iff hmLt] at hq
    rcases hq with ⟨_, _, h1 | h2⟩ | rfl | rfl
    · exact Or.inl ((zmod_eq_natCast_iff_val hmLx q.1).mpr h1)
    · exact Or.inr ((zmod_eq_natCast_iff_val hmLt q.2).mpr h2)
    · exact Or.inr rfl
    · exact Or.inl rfl
  by_cases hm0 : m = 0
  · subst hm0; rcases h12 with hq1 | hq2
    · have hq1' : q.1 = 1 := by simpa using hq1
      exact hN (by
        rw [show q - (1, 1) = (0, q.2 - 1) from Prod.ext (by simp [hq1']) rfl]
        exact mem_startCzAncNb_of_x1_sub hq1')
    · have hq2' : q.2 = 1 := by simpa using hq2
      exact hN (by
        rw [show q - (1, 1) = (q.1 - 1, 0) from Prod.ext rfl (by simp [hq2'])]
        exact mem_startCzAncNb_of_y1_sub hq2')
  · rw [mem_torusLayer_lt_iff hmLt] at hL
    have hm1x : (m : ZMod Lx) ≠ 0 := zmod_natCast_ne_zero (by omega) (by omega)
    have hm1y : (m : ZMod Ly) ≠ 0 := zmod_natCast_ne_zero (by omega) (by omega)
    rcases h12 with hq1 | hq2
    · have hsub : ((m + 1 : ℕ) : ZMod Lx) - 1 = (m : ZMod Lx) := by push_cast; ring
      rcases hL with ⟨hL1, _, _⟩ | hL' | hL'
      · simp only [Prod.fst_sub, hq1, hsub, ZMod.val_natCast_of_lt (by omega : m < Lx)] at hL1
        omega
      · exact hm1x (by simpa [hq1, hsub] using (Prod.ext_iff.mp hL').1)
      · have hv := congr_arg ZMod.val (Prod.ext_iff.mp hL').1
        simp only [Prod.fst_sub, hq1, hsub, ZMod.val_natCast_of_lt (by omega : m < Lx),
          ZMod.val_natCast_of_lt hmLx] at hv; omega
    · have hsub : ((m + 1 : ℕ) : ZMod Ly) - 1 = (m : ZMod Ly) := by push_cast; ring
      rcases hL with ⟨_, hL2, _⟩ | hL' | hL'
      · simp only [Prod.snd_sub, hq2, hsub, ZMod.val_natCast_of_lt (by omega : m < Ly)] at hL2
        omega
      · have hv := congr_arg ZMod.val (Prod.ext_iff.mp hL').2
        simp only [Prod.snd_sub, hq2, hsub, ZMod.val_natCast_of_lt (by omega : m < Ly),
          ZMod.val_natCast_of_lt hmLt] at hv; omega
      · exact hm1y (by simpa [hq2, hsub] using (Prod.ext_iff.mp hL').2)

private lemma moveCxX_singleton_of_mem_torusLayer (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    {m : ℕ} (hm : m < Ly - 1) {q : TorusSite Lx Ly}
    (hq : q ∈ (torusLayer (Lx := Lx) (Ly := Ly) (m + 1))) :
    moveCxX m {physIdx q} =
      ((plaquetteCorners (q - (1, 1)) \ (startCzAncNb q).image Subtype.val) ∩
        torusLayer (m + 1)).image physIdx := by
  have hmLt : m + 1 < Ly := by omega
  have hmLx : m + 1 < Lx := by omega
  have hLx : 3 ≤ Lx := by omega
  let fH : ℕ → ExtQubit Lx Ly := fun k ↦ physIdx ((k : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly))
  let fV : ℕ → ExtQubit Lx Ly := fun k ↦ physIdx (((m + 1 : ℕ) : ZMod Lx), (k : ZMod Ly))
  let T := (plaquetteCorners (q - (1, 1)) \ (startCzAncNb q).image Subtype.val) ∩
    torusLayer (m + 1)
  have hqT : q ∈ T := Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_plaquetteCorners_sub.mpr
    (Or.inr (Or.inr (Or.inr rfl))), q_notMem_startCzAncNb_image hLx hLy q⟩, hq⟩
  have hnot11 := notMem_T_sub11 hLy hLxLy hm hq
  have hmem_m1 : ∀ {n : ℕ} [NeZero n], 2 ≤ n → m + 1 < n → ∀ j ∈ Set.Icc (m + 2) n,
      ∀ a : ZMod n, a = ((m + 1 : ℕ) : ZMod n) → (j : ZMod n) ≠ a :=
    fun {n} _ _ hlt j hj a ha he ↦ by
      rw [Set.mem_Icc] at hj
      have := zmod_natCast_injOn_Icc (a := 2) (b := n) le_rfl le_rfl
        ⟨by omega, hj.2⟩ ⟨by omega, hlt.le⟩ (he.trans ha); omega
  have hT_sub_01 : q.2 = ((m + 1 : ℕ) : ZMod Ly) → q - (0, 1) ∉ T := fun hq2 h ↦ by
    rcases Finset.mem_inter.mp h with ⟨hS, hL⟩; have hN := (Finset.mem_sdiff.mp hS).2
    by_cases hm0 : m = 0
    · subst hm0; have hq2' : q.2 = 1 := by simpa using hq2
      exact hN (by
        rw [show q - (0, 1) = (q.1, 0) from Prod.ext (by simp) (by simp [hq2'])]
        exact mem_startCzAncNb_of_y1_self hq2')
    · rw [mem_torusLayer_lt_iff hmLt] at hL
      have hsub : ((m + 1 : ℕ) : ZMod Ly) - 1 = (m : ZMod Ly) := by push_cast; ring
      rcases hL with ⟨_, hL2, _⟩ | hL' | hL'
      · simp only [Prod.snd_sub, hq2, hsub, ZMod.val_natCast_of_lt (by omega : m < Ly)] at hL2
        omega
      · have hv := congr_arg ZMod.val (Prod.ext_iff.mp hL').2
        simp only [Prod.snd_sub, hq2, hsub, ZMod.val_natCast_of_lt (by omega : m < Ly),
          ZMod.val_natCast_of_lt hmLt] at hv; omega
      · exact zmod_natCast_ne_zero (n := Ly) (k := m) (by omega) (by omega)
          (by simpa [hq2, hsub] using (Prod.ext_iff.mp hL').2)
  have hT_sub_10 : q.1 = ((m + 1 : ℕ) : ZMod Lx) → q - (1, 0) ∉ T := fun hq1 h ↦ by
    rcases Finset.mem_inter.mp h with ⟨hS, hL⟩; have hN := (Finset.mem_sdiff.mp hS).2
    by_cases hm0 : m = 0
    · subst hm0; have hq1' : q.1 = 1 := by simpa using hq1
      exact hN (by
        rw [show q - (1, 0) = (0, q.2) from Prod.ext (by simp [hq1']) (by simp)]
        exact mem_startCzAncNb_of_x1_self hq1')
    · rw [mem_torusLayer_lt_iff hmLt] at hL
      have hsub : ((m + 1 : ℕ) : ZMod Lx) - 1 = (m : ZMod Lx) := by push_cast; ring
      rcases hL with ⟨hL1, _, _⟩ | hL' | hL'
      · simp only [Prod.fst_sub, hq1, hsub, ZMod.val_natCast_of_lt (by omega : m < Lx)] at hL1
        omega
      · exact zmod_natCast_ne_zero (n := Lx) (k := m) (by omega) (by omega)
          (by simpa [hq1, hsub] using (Prod.ext_iff.mp hL').1)
      · have hv := congr_arg ZMod.val (Prod.ext_iff.mp hL').1
        simp only [Prod.fst_sub, hq1, hsub, ZMod.val_natCast_of_lt (by omega : m < Lx),
          ZMod.val_natCast_of_lt hmLx] at hv; omega
  have hcxV_disj : ∀ (p r : TorusSite Lx Ly),
      p.2 = ((m + 1 : ℕ) : ZMod Ly) → r.2 = ((m + 1 : ℕ) : ZMod Ly) →
      cxStaircaseXSet (m + 2) Ly fV {physIdx p, physIdx r} = {physIdx p, physIdx r} :=
    fun p r hp2 hr2 ↦ cxStaircaseXSet_of_disjoint _ fun j hj he ↦ by
      dsimp only [fV] at he
      simp only [Finset.mem_insert, Finset.mem_singleton, physIdx_inj] at he
      rcases he with he | he
      · exact hmem_m1 (by omega) hmLt j hj p.2 hp2 (Prod.ext_iff.mp he).2
      · exact hmem_m1 (by omega) hmLt j hj r.2 hr2 (Prod.ext_iff.mp he).2
  have hqL := hq; rw [mem_torusLayer_lt_iff hmLt] at hqL
  have h2_or_1 : q.2 = ((m + 1 : ℕ) : ZMod Ly) ∨ q.1 = ((m + 1 : ℕ) : ZMod Lx) := by
    rcases hqL with ⟨_, _, h1eq | h2eq⟩ | rfl | rfl
    · exact Or.inr ((zmod_eq_natCast_iff_val hmLx q.1).mpr h1eq)
    · exact Or.inl ((zmod_eq_natCast_iff_val hmLt q.2).mpr h2eq)
    · exact Or.inl rfl
    · exact Or.inr rfl
  by_cases hq2 : q.2 = ((m + 1 : ℕ) : ZMod Ly)
  · by_cases hq1 : q.1 = ((m + 1 : ℕ) : ZMod Lx)
    · have hcxH : cxStaircaseXSet (m + 2) Lx fH {physIdx q} = {physIdx q} :=
        cxStaircaseXSet_of_disjoint _ fun j hj he ↦ hmem_m1 (by omega) hmLx j hj q.1 hq1
          (Prod.ext_iff.mp (physIdx_inj.mp (Finset.mem_singleton.mp he))).1
      rw [moveCxX_def]; change cxStaircaseXSet (m + 2) Ly fV (cxStaircaseXSet (m + 2) Lx fH _) = _
      rw [hcxH, show ({physIdx q} : Finset _) = {physIdx q, physIdx q} by simp,
        hcxV_disj q q hq2 hq2, Finset.pair_eq_singleton]
      refine image_physIdx_eq_singleton hqT fun p hpT ↦ ?_
      rcases mem_plaquetteCorners_sub.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hpT).1).1 with
        rfl | rfl | rfl | rfl
      · exact absurd hpT hnot11
      · exact absurd hpT (hT_sub_01 hq2)
      · exact absurd hpT (hT_sub_10 hq1)
      · rfl
    · let k : ℕ := if q.1 = 0 then Lx else q.1.val
      have hk_ge : m + 2 ≤ k := by
        by_cases h0 : q.1 = 0
        · simp [k, h0]; omega
        · simp only [k, h0, ↓reduceIte]
          have hne : q.1.val ≠ m + 1 := fun hv ↦ hq1 ((zmod_eq_natCast_iff_val hmLx q.1).mpr hv)
          rcases hqL with ⟨h1, _, _⟩ | h' | h'
          · omega
          · exact absurd (Prod.ext_iff.mp h').1 h0
          · rw [(Prod.ext_iff.mp h').1, ZMod.val_natCast_of_lt hmLx] at hne; exact absurd rfl hne
      have hk_le : k ≤ Lx := by
        by_cases h0 : q.1 = 0 <;> simp [k, h0, (ZMod.val_lt q.1).le]
      have hkq1 : (k : ZMod Lx) = q.1 := by
        by_cases h0 : q.1 = 0 <;> simp [k, h0]
      have hfk : fH k = physIdx q := by
        dsimp only [fH]; rw [hkq1, ← hq2]
      have hfkm : fH (k - 1) = physIdx (q - (1, 0)) := by
        simp only [fH, physIdx_inj]; ext
        · rw [Nat.cast_sub (by omega), Nat.cast_one, hkq1, Prod.fst_sub]
        · rw [Prod.snd_sub, hq2, sub_zero]
      rw [moveCxX_def]; change cxStaircaseXSet (m + 2) Ly fV (cxStaircaseXSet (m + 2) Lx fH _) = _
      rw [← hfk, cxStaircaseXSet_singleton (by omega) fH (injOn_moveH m) hk_ge hk_le,
        hfk, hfkm, hcxV_disj q (q - (1, 0)) hq2 (by simp [hq2])]
      have hqm_mem : q - (1, 0) ∈ T := by
        refine Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨mem_plaquetteCorners_sub.mpr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩, ?_⟩
        · by_cases hm0 : m = 0
          · subst hm0; have hq2' : q.2 = 1 := by simpa using hq2
            simp only [Finset.mem_image, startCzAncNb_def, Finset.mem_filter, Prod.ext_iff,
              Prod.fst_sub, Prod.snd_sub, sub_zero, hq2']
            rintro ⟨⟨s, hs⟩, ⟨_, hqs⟩, _, hs2⟩
            simp only [startCzPhysNb_def] at hqs
            split_ifs at hqs with h0 hy0
            · exact zmod_one_ne (n := Ly) (by omega) (by rw [← hs2]; simp [h0])
            · exact zmod_one_ne (n := Ly) (by omega) (by rw [← hs2]; exact hy0)
            · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, hq2'] at hqs
              exact hq1 (by simpa using hqs.elim (fun e ↦ e.1) (fun e ↦ e.1))
          · rw [startCzAncNb_eq_empty_of_mem_torusLayer_ge2 hLy hLxLy (by omega) hmLt hq]; simp
        · rw [mem_torusLayer_lt_iff hmLt]; left
          refine ⟨?_, by rw [Prod.snd_sub, hq2, sub_zero, ZMod.val_natCast_of_lt hmLt],
            Or.inr (by rw [Prod.snd_sub, hq2, sub_zero, ZMod.val_natCast_of_lt hmLt])⟩
          by_cases h0 : q.1 = 0
          · rw [Prod.fst_sub, h0, zero_sub, zmod_neg_one_val (n := Lx) (by omega)]; omega
          · rw [Prod.fst_sub, zmod_sub_one_val h0]
            have : q.1.val ≥ m + 2 := by simpa [k, h0] using hk_ge
            omega
      refine image_physIdx_eq_pair hqT hqm_mem fun p hpT ↦ ?_
      rcases mem_plaquetteCorners_sub.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hpT).1).1 with
        rfl | rfl | rfl | rfl
      · exact absurd hpT hnot11
      · exact absurd hpT (hT_sub_01 hq2)
      · exact Or.inr rfl
      · exact Or.inl rfl
  · have hq1 : q.1 = ((m + 1 : ℕ) : ZMod Lx) := h2_or_1.resolve_left hq2
    let k : ℕ := if q.2 = 0 then Ly else q.2.val
    have hk_ge : m + 2 ≤ k := by
      by_cases h0 : q.2 = 0
      · simp [k, h0]; omega
      · simp only [k, h0, ↓reduceIte]
        have hne : q.2.val ≠ m + 1 := fun hv ↦ hq2 ((zmod_eq_natCast_iff_val hmLt q.2).mpr hv)
        rcases hqL with ⟨_, h2, _⟩ | h' | h'
        · omega
        · rw [(Prod.ext_iff.mp h').2, ZMod.val_natCast_of_lt hmLt] at hne; exact absurd rfl hne
        · exact absurd (Prod.ext_iff.mp h').2 h0
    have hk_le : k ≤ Ly := by
      by_cases h0 : q.2 = 0 <;> simp [k, h0, (ZMod.val_lt q.2).le]
    have hkq2 : (k : ZMod Ly) = q.2 := by
      by_cases h0 : q.2 = 0 <;> simp [k, h0]
    have hcxH : cxStaircaseXSet (m + 2) Lx fH {physIdx q} = {physIdx q} :=
      cxStaircaseXSet_of_disjoint _ fun j _ he ↦
        hq2 (Prod.ext_iff.mp (physIdx_inj.mp (Finset.mem_singleton.mp he))).2.symm
    have hfk : fV k = physIdx q := by
      dsimp only [fV]; rw [hkq2, ← hq1]
    have hfkm : fV (k - 1) = physIdx (q - (0, 1)) := by
      simp only [fV, physIdx_inj]; ext
      · rw [Prod.fst_sub, hq1, sub_zero]
      · rw [Nat.cast_sub (by omega), Nat.cast_one, hkq2, Prod.snd_sub]
    rw [moveCxX_def]; change cxStaircaseXSet (m + 2) Ly fV (cxStaircaseXSet (m + 2) Lx fH _) = _
    rw [hcxH, ← hfk, cxStaircaseXSet_singleton (by omega) fV (injOn_moveV m) hk_ge hk_le, hfk, hfkm]
    have hqm_mem : q - (0, 1) ∈ T := by
      refine Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨mem_plaquetteCorners_sub.mpr (Or.inr (Or.inl rfl)), ?_⟩, ?_⟩
      · by_cases hm0 : m = 0
        · subst hm0; have hq1' : q.1 = 1 := by simpa using hq1
          simp only [Finset.mem_image, startCzAncNb_def, Finset.mem_filter, Prod.ext_iff,
            Prod.fst_sub, Prod.snd_sub, sub_zero, hq1']
          rintro ⟨⟨s, hs⟩, ⟨_, hqs⟩, hs1, _⟩
          simp only [startCzPhysNb_def] at hqs
          split_ifs at hqs with h0 hy0
          · exact zmod_one_ne (n := Lx) (by omega) (by rw [← hs1]; simp [h0])
          · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, hq1'] at hqs
            exact hq2 (by simpa using hqs.elim (fun e ↦ e.2) (fun e ↦ e.2))
          · exact zmod_one_ne (n := Lx) (by omega) (by rw [← hs1]; exact hs.resolve_right hy0)
        · rw [startCzAncNb_eq_empty_of_mem_torusLayer_ge2 hLy hLxLy (by omega) hmLt hq]; simp
      · rw [mem_torusLayer_lt_iff hmLt]; left
        refine ⟨by rw [Prod.fst_sub, hq1, sub_zero, ZMod.val_natCast_of_lt hmLx], ?_,
          Or.inl (by rw [Prod.fst_sub, hq1, sub_zero, ZMod.val_natCast_of_lt hmLx])⟩
        by_cases h0 : q.2 = 0
        · rw [Prod.snd_sub, h0, zero_sub, zmod_neg_one_val (n := Ly) (by omega)]; omega
        · rw [Prod.snd_sub, zmod_sub_one_val h0]
          have : q.2.val ≥ m + 2 := by simpa [k, h0] using hk_ge
          omega
    refine image_physIdx_eq_pair hqT hqm_mem fun p hpT ↦ ?_
    rcases mem_plaquetteCorners_sub.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hpT).1).1 with
      rfl | rfl | rfl | rfl
    · exact absurd hpT hnot11
    · exact Or.inr rfl
    · exact absurd hpT (hT_sub_10 hq1)
    · exact Or.inl rfl

private lemma uMoveTorus_extXTarget_step (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) {m : ℕ}
    (hm : m < Ly - 1) (q : TorusSite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (uMoveTorus m)
      (moveSeqExtXTarget m q) = moveSeqExtXTarget (m + 1) q := by
  classical
  have hmLt : m + 1 < Ly := by omega
  have hmLx : m + 1 < Lx := by omega
  by_cases hU : q ∈ torusU m
  · have hU' : q ∈ torusU (m + 1) := torusU_mono (Nat.le_succ m) hU
    rw [moveSeqExtXTarget_mem hU, moveSeqExtXTarget_mem hU']
    have hsub := plaquetteCorners_sdiff_startCzAncNb_subset_torusU hLy hLxLy (by omega) hU
    simpa only [Finset.image_empty, Finset.empty_union, Finset.union_empty, pauliXProd_empty,
      one_mul] using conjStarAlgAut_uMoveTorus_of_subset hLxLy hm (Finset.empty_subset _) hsub ∅ ∅
  · by_cases hL : q ∈ torusLayer (m + 1)
    · have hU' : q ∈ torusU (m + 1) := by rw [torusU_succ]; exact Finset.mem_union_right _ hL
      rw [moveSeqExtXTarget_notMem hU, moveSeqExtXTarget_mem hU']
      let szP := plaquetteCorners (q - (1, 1)) ∩ torusU m
      let S := plaquetteCorners (q - (1, 1)) \ (startCzAncNb q).image Subtype.val
      have hszDisj : Disjoint szP (torusLayer (m + 1)) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_right
          (disjoint_torusU_torusLayer hLxLy hm)
      have hcxZ : moveCxZ m (szP.image physIdx) = szP.image physIdx := by
        rw [moveCxZ_def,
          cxStaircaseZSet_of_disjoint (by omega) _ (injOn_moveH m) (fun j hj ↦ by
            simpa only [Finset.image_empty, Finset.union_empty] using
              physIdx_notMem_of_disjoint (A := (∅ : Finset (BoundarySite Lx Ly))) hszDisj
                (moveLayerH_mem_torusLayer hm (by have := (Set.mem_Icc.mp hj).1; omega)
                  (Set.mem_Icc.mp hj).2)),
          cxStaircaseZSet_of_disjoint (by omega) _ (injOn_moveV m) (fun j hj ↦ by
            simpa only [Finset.image_empty, Finset.union_empty] using
              physIdx_notMem_of_disjoint (A := (∅ : Finset (BoundarySite Lx Ly))) hszDisj
                (moveLayerV_mem_torusLayer hLxLy hm (by have := (Set.mem_Icc.mp hj).1; omega)
                  (Set.mem_Icc.mp hj).2))]
      have hcxX : moveCxX m {physIdx q} = (S ∩ torusLayer (m + 1)).image physIdx :=
        moveCxX_singleton_of_mem_torusLayer hLy hLxLy hm hL
      have hZ_disj :
          Disjoint ((torusLayer (m + 1)).image physIdx) (moveCxZ m (szP.image physIdx)) := by
        rw [hcxZ, Finset.disjoint_left]; intro k hkL hkZ
        rcases Finset.mem_image.mp hkL with ⟨p, hpL, rfl⟩
        rcases Finset.mem_image.mp hkZ with ⟨p', hp', he⟩
        exact Finset.disjoint_left.mp hszDisj hp' (physIdx_inj.mp he ▸ hpL)
      have hH : ((torusLayer (m + 1)).image physIdx) ∩ moveCxX m {physIdx q} ∩
          moveCxZ m (szP.image physIdx) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦
        Finset.disjoint_left.mp hZ_disj (Finset.mem_inter.mp (Finset.mem_inter.mp hk).1).1
          (Finset.mem_inter.mp hk).2
      have hInter_X : ((torusLayer (m + 1)).image physIdx) ∩
          symmDiff (moveCxX m {physIdx q}) (moveCxZ m (szP.image physIdx)) =
          moveCxX m {physIdx q} := by
        ext k; simp only [Finset.mem_inter, Finset.mem_symmDiff]
        constructor
        · rintro ⟨hkL, ⟨hkX, _⟩ | ⟨hkZ, _⟩⟩
          · exact hkX
          · exact absurd hkZ (Finset.disjoint_left.mp hZ_disj hkL)
        · intro hkX
          have hkL : k ∈ (torusLayer (m + 1)).image physIdx := by
            rw [hcxX] at hkX; exact Finset.image_subset_image Finset.inter_subset_right hkX
          exact ⟨hkL, Or.inl ⟨hkX, Finset.disjoint_left.mp hZ_disj hkL⟩⟩
      have hmoX : moveOutX m {physIdx q} (szP.image physIdx) = ∅ := by
        rw [moveOutX_def, hInter_X, symmDiff_self, Finset.bot_eq_empty]
      have hS_eq : symmDiff szP (S ∩ torusLayer (m + 1)) = S := by
        have hdisj : Disjoint szP (S ∩ torusLayer (m + 1)) :=
          Finset.disjoint_of_subset_right Finset.inter_subset_right hszDisj
        rw [Disjoint.symmDiff_eq_sup hdisj]; ext p
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, szP, S]
        constructor
        · rintro (⟨hpP, hpU⟩ | ⟨⟨hpP, hpN⟩, _⟩)
          · refine ⟨hpP, ?_⟩
            by_cases hm0 : m = 0
            · subst hm0; simp [torusU_zero] at hpU
            · rw [startCzAncNb_eq_empty_of_mem_torusLayer_ge2 hLy hLxLy (by omega) hmLt hL]; simp
          · exact ⟨hpP, hpN⟩
        · rintro ⟨hpP, hpN⟩
          by_cases hpL : p ∈ torusLayer (m + 1)
          · exact Or.inr ⟨⟨hpP, hpN⟩, hpL⟩
          · left; refine ⟨hpP, ?_⟩
            by_cases hm0 : m = 0
            · subst hm0; have hqU1 : q ∈ torusU 1 := by rw [torusU_one]; exact hL
              have hmem := plaquetteCorners_sdiff_startCzAncNb_subset_torusU hLy hLxLy (by omega)
                hqU1 (Finset.mem_sdiff.mpr ⟨hpP, hpN⟩)
              rw [torusU_one] at hmem; exact absurd hmem hpL
            · have hpU1 := plaquetteCorners_sub_subset_torusU_succ hLy hLxLy (by omega) hmLt hL hpP
              rw [torusU_succ, Finset.mem_union] at hpU1; exact hpU1.resolve_right hpL
      have hmOZ : moveOutZ m {physIdx q} (szP.image physIdx) = S.image physIdx := by
        rw [moveOutZ_def, hmoX]; dsimp only
        rw [symmDiffFold_eq_empty _ _ (fun _ _ ↦ by simp), symmDiff_empty_r]
        simp only [Finset.notMem_empty, ↓reduceIte, symmDiff_empty_r]
        rw [moveHZ_def, hInter_X, hcxZ, hcxX, symmDiff_image (physIdx_injective Lx Ly), hS_eq]
      have hres := conjStarAlgAut_uMoveTorus_pauliWord hLxLy hm {physIdx q} (szP.image physIdx)
        hH (by simp [hmoX]) (by simp [hmoX]) (by simp [hmoX])
      rw [pauliXProd_singleton, ← extX_def, hmoX, hmOZ, pauliXProd_empty, one_mul] at hres
      exact hres
    · have hU' : q ∉ torusU (m + 1) := by
        rw [torusU_succ, Finset.mem_union]; rintro (h | h); exacts [hU h, hL h]
      rw [moveSeqExtXTarget_notMem hU, moveSeqExtXTarget_notMem hU']
      let szP := plaquetteCorners (q - (1, 1)) ∩ torusU m
      have hqDisj : Disjoint ({q} : Finset (TorusSite Lx Ly)) (torusLayer (m + 1)) :=
        Finset.disjoint_singleton_left.mpr hL
      have hszDisj : Disjoint szP (torusLayer (m + 1)) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_right
          (disjoint_torusU_torusLayer hLxLy hm)
      have hCz : (torusMoveCzEdges m).filter (fun e ↦
          e.1 ∈ ({q} : Finset _).image physIdx ∪ (∅ : Finset _).image ancIdx ∧
          e.2 ∈ ({q} : Finset _).image physIdx ∪ (∅ : Finset _).image ancIdx) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun e he hmem ↦ by
          simp only [Finset.image_singleton, Finset.image_empty, Finset.union_empty,
            Finset.mem_singleton] at hmem
          exact torusMoveCzEdges_ne m e he (hmem.1.trans hmem.2.symm)
      have hU0₁ : ¬ (physIdx (((m + 1 : ℕ) : ZMod Lx), 0) ∈
            ({q} : Finset _).image physIdx ∪ (∅ : Finset _).image ancIdx ∧
          physIdx (((m + 2 : ℕ) : ZMod Lx), 0) ∈
            ({q} : Finset _).image physIdx ∪ (∅ : Finset _).image ancIdx) := by
        simp only [Finset.image_singleton, Finset.image_empty, Finset.union_empty,
          Finset.mem_singleton, physIdx_inj]; rintro ⟨h1, h2⟩
        have := zmod_natCast_injOn_Icc (n := Lx) (a := 2) (b := Lx) le_rfl le_rfl
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Prod.ext_iff.mp (h1.trans h2.symm)).1
        omega
      have hU0₂ : ¬ (physIdx (0, ((m + 1 : ℕ) : ZMod Ly)) ∈
            ({q} : Finset _).image physIdx ∪ (∅ : Finset _).image ancIdx ∧
          physIdx (0, ((m + 2 : ℕ) : ZMod Ly)) ∈
            ({q} : Finset _).image physIdx ∪ (∅ : Finset _).image ancIdx) := by
        simp only [Finset.image_singleton, Finset.image_empty, Finset.union_empty,
          Finset.mem_singleton, physIdx_inj]; rintro ⟨h1, h2⟩
        have := zmod_natCast_injOn_Icc (n := Ly) (a := 2) (b := Ly) le_rfl le_rfl
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Prod.ext_iff.mp (h1.trans h2.symm)).2
        omega
      have hres := conjStarAlgAut_uMoveTorus_of_disjoint hLxLy hm hqDisj hszDisj ∅ ∅ hCz hU0₁ hU0₂
      simp only [Finset.image_singleton, Finset.image_empty, Finset.union_empty,
        pauliXProd_singleton, ← extX_def, Finset.mem_singleton, physIdx_inj] at hres
      have h01_ne : (0, ((m + 1 : ℕ) : ZMod Ly)) ≠ q := fun h ↦ hL (h ▸ by
        rw [mem_torusLayer_lt_iff hmLt]; exact Or.inr (Or.inl rfl))
      have h10_ne : (((m + 1 : ℕ) : ZMod Lx), 0) ≠ q := fun h ↦ hL (h ▸ by
        rw [mem_torusLayer_lt_iff hmLt]; exact Or.inr (Or.inr rfl))
      have hpd : ∀ {e b}, e ∈ torusMoveCzEdges (Lx := Lx) (Ly := Ly) m →
          b ∈ symmDiff (if e.1 ∈ ({physIdx q} : Finset _) then ({e.2} : Finset _) else ∅)
            (if e.2 ∈ ({physIdx q} : Finset _) then ({e.1} : Finset _) else ∅) →
          ∃ p ∈ torusLayer (m + 1) \
            {(0, ((m + 1 : ℕ) : ZMod Ly)), (((m + 1 : ℕ) : ZMod Lx), 0)},
            ∃ d ∈ (torusMoveDirs : Finset (TorusSite Lx Ly)),
              p + d = q ∧ e = (physIdx p, physIdx q) ∧ b = physIdx p := fun {e b} he hb ↦ by
        have he' := torusMoveCzEdges_ne m _ he; rw [torusMoveCzEdges_def] at he
        rcases Finset.mem_image.mp he with ⟨⟨p, d⟩, hpd', rfl⟩
        have hpd'' := Finset.mem_filter.mp hpd'
        have hpL := (Finset.mem_product.mp hpd''.1).1
        have hd := (Finset.mem_product.mp hpd''.1).2
        rcases (mem_czEdgeFlip_singleton he').mp hb with ⟨h1, rfl⟩ | ⟨h2, rfl⟩
        · exact absurd (physIdx_inj.mp h1 ▸ (Finset.mem_sdiff.mp hpL).1) hL
        · obtain hqeq := physIdx_inj.mp h2
          exact ⟨p, hpL, d, hd, hqeq, by simp [hqeq], rfl⟩
      have hfold : symmDiffFold (torusMoveCzEdges m) (fun e ↦
            symmDiff (if e.1 ∈ ({physIdx q} : Finset _) then {e.2} else ∅)
              (if e.2 ∈ ({physIdx q} : Finset _) then {e.1} else ∅)) =
          (plaquetteCorners (q - (1, 1)) ∩ (torusLayer (m + 1) \
            {(0, ((m + 1 : ℕ) : ZMod Ly)), (((m + 1 : ℕ) : ZMod Lx), 0)})).image physIdx := by
        refine symmDiffFold_eq_biUnion _ _ _ (fun b e₁ he₁ e₂ he₂ hb₁ hb₂ ↦ ?_) (fun b ↦ ?_)
        · rcases hpd he₁ hb₁ with ⟨p₁, _, _, _, _, rfl, rfl⟩
          rcases hpd he₂ hb₂ with ⟨p₂, _, _, _, _, rfl, hb2⟩
          exact congrArg (fun x ↦ (x, physIdx q)) hb2
        · simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_sdiff]
          refine ⟨?_, fun ⟨e, he, hb⟩ ↦ ?_⟩
          · rintro ⟨p, ⟨hpP, hpL⟩, rfl⟩
            have hp_ne : p ≠ q := fun h ↦ hL (h ▸ hpL.1)
            have hd_ex : ∃ d ∈ (torusMoveDirs : Finset (TorusSite Lx Ly)), p + d = q := by
              rw [mem_plaquetteCorners_sub] at hpP
              rcases hpP with rfl | rfl | rfl | rfl
              · exact ⟨(1, 1), by simp [torusMoveDirs_def], by ext <;> simp⟩
              · exact ⟨(0, 1), by simp [torusMoveDirs_def], by ext <;> simp⟩
              · exact ⟨(1, 0), by simp [torusMoveDirs_def], by ext <;> simp⟩
              · exact absurd rfl hp_ne
            rcases hd_ex with ⟨d, hd, hpd'⟩
            refine ⟨(physIdx p, physIdx q), ?_, ?_⟩
            · rw [torusMoveCzEdges_def]
              exact Finset.mem_image.mpr ⟨(p, d), Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr hpL, hd⟩, hpd' ▸ hL⟩, by simp [hpd']⟩
            · rw [mem_czEdgeFlip_singleton (fun h ↦ hp_ne (physIdx_inj.mp h))]
              exact Or.inr ⟨rfl, rfl⟩
          · rcases hpd he hb with ⟨p, hpL, d, hd, rfl, _, rfl⟩
            refine ⟨p, ⟨?_, Finset.mem_sdiff.mp hpL⟩, rfl⟩
            rw [mem_plaquetteCorners_sub]
            rcases (by simpa [torusMoveDirs_def] using hd :
                d = (1, 0) ∨ d = (0, 1) ∨ d = (1, 1)) with rfl | rfl | rfl
            · exact Or.inr (Or.inr (Or.inl (by ext <;> simp)))
            · exact Or.inr (Or.inl (by ext <;> simp))
            · exact Or.inl (by ext <;> simp)
      have h1U_y : ∀ k : ZMod Ly, ((1 : ZMod Lx), k) ∈ torusU (m + 1) := fun k ↦ by
        rw [mem_torusU_iff hLxLy hmLt]
        by_cases hk : k = 0
        · exact Or.inr (Or.inl ⟨hk, by dsimp; rw [ZMod.val_one'' (by omega)],
            by dsimp; rw [ZMod.val_one'' (by omega)]; omega⟩)
        · exact Or.inr (Or.inr ⟨zmod_one_ne (by omega), hk, by
            dsimp; rw [ZMod.val_one'' (by omega)]; exact (min_le_left _ _).trans (by omega)⟩)
      have h1U_x : ∀ k : ZMod Lx, (k, (1 : ZMod Ly)) ∈ torusU (m + 1) := fun k ↦ by
        rw [mem_torusU_iff hLxLy hmLt]
        by_cases hk : k = 0
        · exact Or.inl ⟨hk, by dsimp; rw [ZMod.val_one'' (by omega)],
            by dsimp; rw [ZMod.val_one'' (by omega)]; omega⟩
        · exact Or.inr (Or.inr ⟨hk, zmod_one_ne (by omega), by
            dsimp; rw [ZMod.val_one'' (by omega)]; exact (min_le_right _ _).trans (by omega)⟩)
      have h02_iff : ((0 : ZMod Lx), ((m + 2 : ℕ) : ZMod Ly)) = q ↔
          (0, ((m + 1 : ℕ) : ZMod Ly)) ∈ plaquetteCorners (q - (1, 1)) := by
        rw [mem_plaquetteCorners_sub]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · right; left; rw [← h]; ext <;> simp; ring
        · rcases h with h | h | h | h
          · have hq1 : q = (1, ((m + 2 : ℕ) : ZMod Ly)) := by
              rw [← sub_add_cancel q (1, 1), ← h]; ext <;> simp; ring
            exact absurd (hq1 ▸ h1U_y _) hU'
          · rw [← sub_add_cancel q (0, 1), ← h]; ext <;> simp; ring
          · have hq1 : q = (1, ((m + 1 : ℕ) : ZMod Ly)) := by
              rw [← sub_add_cancel q (1, 0), ← h]; ext <;> simp
            exact absurd (hq1 ▸ h1U_y _) hU'
          · exact absurd h h01_ne
      have h20_iff : (((m + 2 : ℕ) : ZMod Lx), (0 : ZMod Ly)) = q ↔
          (((m + 1 : ℕ) : ZMod Lx), 0) ∈ plaquetteCorners (q - (1, 1)) := by
        rw [mem_plaquetteCorners_sub]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · right; right; left; rw [← h]; ext <;> simp; ring
        · rcases h with h | h | h | h
          · have hq1 : q = (((m + 2 : ℕ) : ZMod Lx), 1) := by
              rw [← sub_add_cancel q (1, 1), ← h]; ext <;> simp; ring
            exact absurd (hq1 ▸ h1U_x _) hU'
          · have hq1 : q = (((m + 1 : ℕ) : ZMod Lx), 1) := by
              rw [← sub_add_cancel q (0, 1), ← h]; ext <;> simp
            exact absurd (hq1 ▸ h1U_x _) hU'
          · rw [← sub_add_cancel q (1, 0), ← h]; ext <;> simp; ring
          · exact absurd h h10_ne
      have h_ite_img : ∀ (P : Prop) [Decidable P] (a : TorusSite Lx Ly),
          (if P then ({physIdx a} : Finset (ExtQubit Lx Ly)) else ∅) =
            (if P then ({a} : Finset (TorusSite Lx Ly)) else ∅).image physIdx :=
        fun P _ a ↦ by split_ifs <;> simp
      simp only [h01_ne, h10_ne, ↓reduceIte, symmDiff_empty_l, symmDiff_empty_r] at hres
      simp only [Finset.mem_singleton] at hfold
      rw [hres, hfold, h_ite_img, h_ite_img]
      simp only [h02_iff, h20_iff, symmDiff_image (physIdx_injective Lx Ly), symmDiff_assoc]
      refine congrArg (fun (S : Finset (TorusSite Lx Ly)) ↦
        extX q * pauliZProd (S.image physIdx)) ?_
      have h01L : ((0 : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly)) ∈ torusLayer (m + 1) := by
        rw [mem_torusLayer_lt_iff hmLt]; exact Or.inr (Or.inl rfl)
      have h10L : (((m + 1 : ℕ) : ZMod Lx), (0 : ZMod Ly)) ∈ torusLayer (m + 1) := by
        rw [mem_torusLayer_lt_iff hmLt]; exact Or.inr (Or.inr rfl)
      have h01_ne_10 : ((0 : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly)) ≠
          (((m + 1 : ℕ) : ZMod Lx), 0) := fun h ↦
        zmod_natCast_ne_zero (n := Ly) (by omega) hmLt (by simpa using (Prod.ext_iff.mp h).2)
      have hL_eq : ∀ (P L : Finset (TorusSite Lx Ly)) (a b : TorusSite Lx Ly),
          a ∈ L → b ∈ L → a ≠ b →
          symmDiff (P ∩ (L \ {a, b}))
            (symmDiff (if a ∈ P then {a} else ∅) (if b ∈ P then {b} else ∅)) = P ∩ L := by
        intro P L a b ha hb hab; ext p
        simp only [Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases hpa : p = a
        · subst p; by_cases haP : a ∈ P <;> by_cases hbP : b ∈ P <;> simp [ha, haP, hbP, hab]
        · by_cases hpb : p = b
          · subst p; by_cases haP : a ∈ P <;> by_cases hbP : b ∈ P <;> simp [hb, haP, hbP, hpa]
          · by_cases haP : a ∈ P <;> by_cases hbP : b ∈ P <;> simp [hpa, hpb, haP, hbP]
      have hdisj : Disjoint szP (plaquetteCorners (q - (1, 1)) ∩ torusLayer (m + 1)) :=
        Finset.disjoint_of_subset_right Finset.inter_subset_right hszDisj
      rw [hL_eq _ _ _ _ h01L h10L h01_ne_10, Disjoint.symmDiff_eq_sup hdisj, torusU_succ,
        Finset.inter_union_distrib_left]

/-- Exact loop invariant for `uMoveSeq m` on `extX q` (`0 ≤ m ≤ Ly - 1`). -/
theorem conjStarAlgAut_uMoveSeq_extX (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) {m : ℕ} (hm : m ≤ Ly - 1)
    (q : TorusSite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (uMoveSeq m) (extX q) =
      moveSeqExtXTarget m q := by
  induction m with
  | zero =>
      rw [uMoveSeq_zero, map_one, moveSeqExtXTarget_notMem (by simp [torusU_zero])]
      simp [torusU_zero]
  | succ m ih =>
      rw [uMoveSeq_succ, conjStarAlgAut_mul_apply, ih (by omega)]
      exact uMoveTorus_extXTarget_step hLy hLxLy (by omega) q

/-- Exact image of `extX q` under the full bulk sweep `uBulkTorus`. -/
theorem conjStarAlgAut_uBulkTorus_extX (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (q : TorusSite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uBulkTorus (extX q) =
      pauliZProd
        (((plaquetteCorners (q - (1, 1)) \ (startCzAncNb q).image Subtype.val)).image physIdx) := by
  classical
  have hLx : 3 ≤ Lx := by omega
  rw [uBulkTorus_def, conjStarAlgAut_mul_apply, conjStarAlgAut_uMoveSeq_extX hLy hLxLy le_rfl q]
  by_cases hU : q ∈ torusU (Ly - 1)
  · rw [moveSeqExtXTarget_mem hU]
    have hdisj : Disjoint (plaquetteCorners (q - (1, 1)) \ (startCzAncNb q).image Subtype.val)
        (torusLayer Ly) := by
      have hsub := plaquetteCorners_sdiff_startCzAncNb_subset_torusU hLy hLxLy (by omega) hU
      rw [Finset.disjoint_left]; intro p hp hpL
      rw [← torusU_compl_eq_torusLayer (by omega) hLxLy, Finset.mem_sdiff] at hpL
      exact hpL.2 (hsub hp)
    simpa only [Finset.image_empty, Finset.union_empty] using
      conjStarAlgAut_uFinalTorus_of_disjoint_Z hdisj ∅
  · rw [moveSeqExtXTarget_notMem hU]
    have hqL : q ∈ torusLayer Ly := by
      rw [← torusU_compl_eq_torusLayer (by omega) hLxLy, Finset.mem_sdiff]
      exact ⟨Finset.mem_univ q, hU⟩
    rw [startCzAncNb_eq_empty_of_mem_torusLayer_top hLy hLxLy hqL, Finset.image_empty,
      Finset.sdiff_empty]
    let szP := plaquetteCorners (q - (1, 1)) ∩ torusU (Ly - 1)
    let fTop : ℕ → ExtQubit Lx Ly := fun k ↦ physIdx ((k : ZMod Lx), (0 : ZMod Ly))
    have hszDisj : Disjoint szP (torusLayer Ly) := by
      rw [Finset.disjoint_left]; intro p hp hpL
      rw [← torusU_compl_eq_torusLayer (by omega) hLxLy, Finset.mem_sdiff] at hpL
      exact hpL.2 (Finset.mem_inter.mp hp).2
    have hqL' := hqL; rw [mem_torusLayer_ge_iff le_rfl] at hqL'
    have hq2 : q.2 = 0 := hqL'.elim (fun h ↦ by simp [h]) And.right
    have hcx_res : Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
        (cxStaircase (Ly + 1) Lx fTop) (extX q * pauliZProd (szP.image physIdx)) =
        pauliXProd ((plaquetteCorners (q - (1, 1)) ∩ torusLayer Ly).image physIdx) *
          pauliZProd (szP.image physIdx) := by
      rw [extX_def, ← pauliXProd_singleton]
      have h_single : (Lx < Ly + 1 ∨ q.1.val = Ly) →
          (plaquetteCorners (q - (1, 1)) ∩ torusLayer Ly).image physIdx = {physIdx q} := fun hc ↦ by
        symm; refine image_physIdx_eq_singleton (Finset.mem_inter.mpr
          ⟨mem_plaquetteCorners_sub.mpr (Or.inr (Or.inr (Or.inr rfl))), hqL⟩) fun p hp ↦ ?_
        rcases Finset.mem_inter.mp hp with ⟨hpP, hpL⟩
        rw [mem_torusLayer_ge_iff le_rfl] at hpL
        rcases hpP |> mem_plaquetteCorners_sub.mp with rfl | rfl | rfl | rfl
        · exfalso; rcases hpL with h | ⟨_, hp2⟩
          · exact neg_ne_zero.mpr (zmod_one_ne (n := Ly) (by omega))
              (by simpa [hq2] using (Prod.ext_iff.mp h).2.symm)
          · exact neg_ne_zero.mpr (zmod_one_ne (n := Ly) (by omega)) (by simpa [hq2] using hp2)
        · exfalso; rcases hpL with h | ⟨_, hp2⟩
          · exact neg_ne_zero.mpr (zmod_one_ne (n := Ly) (by omega))
              (by simpa [hq2] using (Prod.ext_iff.mp h).2.symm)
          · exact neg_ne_zero.mpr (zmod_one_ne (n := Ly) (by omega)) (by simpa [hq2] using hp2)
        · exfalso; rcases hc with hlt | hLyEq
          · have hLxEq : Lx = Ly := by omega
            have hq00 : q = (0, 0) := by
              rcases hqL' with rfl | ⟨hge, _⟩
              · rfl
              · have := ZMod.val_lt q.1; omega
            rcases hpL with h | ⟨hge, _⟩
            · exact zmod_one_ne (n := Lx) (by omega)
                (neg_eq_zero.mp (by simpa [hq00] using (Prod.ext_iff.mp h).1))
            · simp only [hq00, Prod.fst_sub, zero_sub, zmod_neg_one_val (by omega : 1 ≤ Lx)] at hge
              omega
          · have hq0 : q.1 ≠ 0 := fun h ↦ by rw [h, ZMod.val_zero] at hLyEq; omega
            rcases hpL with h | ⟨hge, _⟩
            · have hv := congr_arg ZMod.val (Prod.ext_iff.mp h).1
              rw [Prod.fst_sub, zmod_sub_one_val hq0, hLyEq, ZMod.val_zero] at hv; omega
            · rw [Prod.fst_sub, zmod_sub_one_val hq0, hLyEq] at hge; omega
        · rfl
      by_cases hlt : Lx < Ly + 1
      · rw [cxStaircase_of_lt hlt, map_one]
        change pauliXProd {physIdx q} * pauliZProd (szP.image physIdx) = _
        congr 2; exact (h_single (Or.inl hlt)).symm
      · have hinj : Set.InjOn fTop (Set.Icc (Ly + 1 - 1) Lx) := fun _ ha _ hb heq ↦
          zmod_natCast_injOn_Icc (by omega) le_rfl ha hb (Prod.ext_iff.mp (physIdx_inj.mp heq)).1
        have hcxZ : cxStaircaseZSet (Ly + 1) Lx fTop (szP.image physIdx) = szP.image physIdx :=
          cxStaircaseZSet_of_disjoint (by omega) fTop hinj fun j hj ↦ by
            have hmem : ((j : ZMod Lx), (0 : ZMod Ly)) ∈ torusLayer Ly := by
              rw [mem_torusLayer_ge_iff le_rfl]
              rcases Nat.eq_or_lt_of_le (Set.mem_Icc.mp hj).2 with rfl | hlt'
              · exact Or.inl (by simp)
              · exact Or.inr ⟨by
                  rw [ZMod.val_natCast_of_lt hlt']; have := (Set.mem_Icc.mp hj).1; omega, rfl⟩
            simpa only [Finset.image_empty, Finset.union_empty] using
              physIdx_notMem_of_disjoint (A := (∅ : Finset (BoundarySite Lx Ly))) hszDisj hmem
        rw [conjStarAlgAut_cxStaircase (by omega) fTop hinj, hcxZ]; congr 2
        by_cases hLyEq : q.1.val = Ly
        · rw [cxStaircaseXSet_of_disjoint _ fun j hj he ↦ by
            have hjI := Set.mem_Icc.mp hj
            have hltq := ZMod.val_lt q.1
            have := zmod_natCast_injOn_Icc (n := Lx) (a := 2) (b := Lx) le_rfl le_rfl
              ⟨by omega, hjI.2⟩ ⟨by omega, by omega⟩
              ((Prod.ext_iff.mp (physIdx_inj.mp (Finset.mem_singleton.mp he))).1.trans
                ((zmod_eq_natCast_iff_val (by omega) q.1).mpr hLyEq))
            omega]
          exact (h_single (Or.inr hLyEq)).symm
        · let k : ℕ := if q.1 = 0 then Lx else q.1.val
          have hk_ge : Ly + 1 ≤ k := by
            by_cases h0 : q.1 = 0
            · simp [k, h0]; omega
            · simp only [k, h0, ↓reduceIte]
              rcases hqL' with rfl | ⟨hge, _⟩
              · exact absurd rfl h0
              · omega
          have hk_le : k ≤ Lx := by by_cases h0 : q.1 = 0 <;> simp [k, h0, (ZMod.val_lt q.1).le]
          have hkq1 : (k : ZMod Lx) = q.1 := by
            by_cases h0 : q.1 = 0 <;> simp [k, h0]
          have hfk : fTop k = physIdx q := by
            simp only [fTop, hkq1]; exact congrArg physIdx (Prod.ext rfl hq2.symm)
          have hfkm : fTop (k - 1) = physIdx (q - (1, 0)) := by
            simp only [fTop, physIdx_inj]; ext
            · rw [Nat.cast_sub (by omega), Nat.cast_one, hkq1, Prod.fst_sub]
            · simp [hq2]
          rw [← hfk, cxStaircaseXSet_singleton (by omega) fTop hinj hk_ge hk_le, hfk, hfkm]
          have hqmL : q - (1, 0) ∈ torusLayer Ly := by
            rw [mem_torusLayer_ge_iff le_rfl]; right
            refine ⟨?_, by simp [hq2]⟩
            by_cases h0 : q.1 = 0
            · rw [Prod.fst_sub, h0, zero_sub, zmod_neg_one_val (by omega)]; omega
            · rw [Prod.fst_sub, zmod_sub_one_val h0]
              have : q.1.val ≥ Ly + 1 := by simpa [k, h0] using hk_ge
              omega
          refine image_physIdx_eq_pair (Finset.mem_inter.mpr
            ⟨mem_plaquetteCorners_sub.mpr (Or.inr (Or.inr (Or.inr rfl))), hqL⟩)
            (Finset.mem_inter.mpr
              ⟨mem_plaquetteCorners_sub.mpr (Or.inr (Or.inr (Or.inl rfl))), hqmL⟩)
            fun p hp ↦ ?_
          rcases Finset.mem_inter.mp hp with ⟨hpP, hpL⟩
          rw [mem_torusLayer_ge_iff le_rfl] at hpL
          rcases mem_plaquetteCorners_sub.mp hpP with rfl | rfl | rfl | rfl
          · exfalso; rcases hpL with h | ⟨_, hp2⟩
            · exact neg_ne_zero.mpr (zmod_one_ne (n := Ly) (by omega))
                (by simpa [hq2] using (Prod.ext_iff.mp h).2.symm)
            · exact neg_ne_zero.mpr (zmod_one_ne (n := Ly) (by omega)) (by simpa [hq2] using hp2)
          · exfalso; rcases hpL with h | ⟨_, hp2⟩
            · exact neg_ne_zero.mpr (zmod_one_ne (n := Ly) (by omega))
                (by simpa [hq2] using (Prod.ext_iff.mp h).2.symm)
            · exact neg_ne_zero.mpr (zmod_one_ne (n := Ly) (by omega)) (by simpa [hq2] using hp2)
          · exact Or.inr rfl
          · exact Or.inl rfl
    rw [uFinalTorus_def, conjStarAlgAut_mul_apply, hcx_res, hadamardLayerTorus_def,
      conjStarAlgAut_hadamardProd]
    have hInter_L : (torusLayer Ly).image physIdx ∩
        symmDiff ((plaquetteCorners (q - (1, 1)) ∩ torusLayer Ly).image physIdx)
          (szP.image physIdx) =
        (plaquetteCorners (q - (1, 1)) ∩ torusLayer Ly).image physIdx := by
      ext m; simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_image]
      constructor
      · rintro ⟨⟨p, hpL, rfl⟩, ⟨⟨r, hr, hre⟩, _⟩ | ⟨⟨r, hr, hre⟩, _⟩⟩
        · exact ⟨r, hr, hre⟩
        · exact absurd (physIdx_inj.mp hre ▸ hpL) (Finset.disjoint_left.mp hszDisj hr)
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨p, hp.2, rfl⟩, Or.inl ⟨⟨p, hp, rfl⟩,
          fun ⟨r, hr, hre⟩ ↦ absurd (physIdx_inj.mp hre ▸ hp.2)
            (Finset.disjoint_left.mp hszDisj hr)⟩⟩
    have hInter_XZ : (torusLayer Ly).image physIdx ∩
        (plaquetteCorners (q - (1, 1)) ∩ torusLayer Ly).image physIdx ∩ szP.image physIdx = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro m hm
      rcases Finset.mem_image.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).1 with
        ⟨p, hpL, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hm).2 with ⟨r, hr, hre⟩
      exact Finset.disjoint_left.mp hszDisj hr (physIdx_inj.mp hre ▸ hpL)
    rw [hInter_XZ, Finset.card_empty, pow_zero, one_smul, hInter_L, symmDiff_self,
      Finset.bot_eq_empty, pauliXProd_empty, one_mul, symmDiff_image (physIdx_injective Lx Ly)]
    congr 2; ext p; simp only [Finset.mem_symmDiff, Finset.mem_inter, szP]
    by_cases hpP : p ∈ plaquetteCorners (q - (1, 1))
    · have hpL_iff : p ∈ torusLayer Ly ↔ p ∉ torusU (Ly - 1) := by
        have h := torusU_compl_eq_torusLayer (Lx := Lx) (Ly := Ly) (by omega) hLxLy
        rw [← h, Finset.mem_sdiff, and_iff_right (Finset.mem_univ p)]
      by_cases hpU : p ∈ torusU (Ly - 1) <;> simp [hpP, hpU, hpL_iff]
    · simp [hpP]

/-- Combined action of `uBulkTorus * uStartTorus` on `extX q`. -/
theorem conjStarAlgAut_uBulkTorus_uStartTorus_extX (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    (q : TorusSite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uBulkTorus * uStartTorus) (extX q) =
      pauliZProd
        (((plaquetteCorners (q - (1, 1)) \ (startCzAncNb q).image Subtype.val)).image physIdx) *
        pauliZProd ((startCzAncNb q).image ancIdx) := by
  have hLx : 3 ≤ Lx := by omega
  rw [conjStarAlgAut_mul_apply, conjStarAlgAut_uStartTorus_extX hLx hLy q, map_mul,
    conjStarAlgAut_uBulkTorus_extX hLy hLxLy q,
    conjStarAlgAut_uBulkTorus_ancPauliZProd hLxLy (startCzAncNb q)]

end PhysicalXSweepInvariant

end Papers.arxiv_2512_21436
