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
public import Papers.arxiv_2512_21436.BondAlgebra

/-!
# Finish Unitaries and Full Torus Duality Circuit

Completes the finite torus duality circuit of `arXiv:2512.21436v1` on `extSpace Lx Ly` under
standard Lean axioms: `uFinish1Torus`, `uFinish2Torus`, `uTorus`/`uTorusEM`, and the induced
bond-algebra automorphisms `uTorusBondEquiv`/`uTorusEMBondEquiv` on `extBondAlgebra Lx Ly`.
-/

public section

namespace Papers.arxiv_2512_21436

open QuantumInformation

section Finish1TorusAction

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

private lemma symmDiff_empty_r {α : Type*} [DecidableEq α] (s : Finset α) : symmDiff s ∅ = s := by
  rw [← Finset.bot_eq_empty, symmDiff_bot]
private lemma symmDiff_empty_l {α : Type*} [DecidableEq α] (s : Finset α) : symmDiff ∅ s = s := by
  rw [← Finset.bot_eq_empty, bot_symmDiff]
private lemma zmod_one_ne {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  simpa using zmod_natCast_ne_zero (n := n) (k := 1) le_rfl (by omega)
private lemma zmod_natCast_sub_one {n : ℕ} (hn : 1 ≤ n) :
    ((n - 1 : ℕ) : ZMod n) = -1 := by
  rw [Nat.cast_sub hn, ZMod.natCast_self, zero_sub, Nat.cast_one]
private lemma zmod_natCast_eq_zero_iff_of_Icc {n j : ℕ} [NeZero n] (hj1 : 1 ≤ j) (hj2 : j ≤ n) :
    ((j : ℕ) : ZMod n) = 0 ↔ j = n := by
  rcases Nat.eq_or_lt_of_le hj2 with rfl | hlt
  · simp
  · exact iff_of_false (zmod_natCast_ne_zero hj1 hlt) (by omega)
private lemma zmod_two_le_val {n : ℕ} [NeZero n] {a : ZMod n} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    2 ≤ a.val := by
  have := zmod_val_mem_Ico ha0
  have : a.val ≠ 1 := fun h ↦ ha1 (by rw [← ZMod.natCast_zmod_val a, h]; simp)
  omega
private lemma zmod_val_sub_one_add_one {n : ℕ} [NeZero n] {k : ZMod n} (hk0 : k ≠ 0)
    (hk1 : k ≠ 1) : 1 ≤ k.val - 1 ∧ k.val < n ∧ (k.val - 1) + 1 = k.val ∧
      (((k.val - 1 : ℕ) : ZMod n)) = k - 1 ∧ ((k.val : ℕ) : ZMod n) = k := by
  have := zmod_two_le_val hk0 hk1
  refine ⟨by omega, ZMod.val_lt k, by omega,
    by rw [Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_zmod_val], ZMod.natCast_zmod_val k⟩
private lemma symmDiffFold_image_ite {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (e : α → γ) (P : γ → Prop) [DecidablePred P] (f : γ → β)
    (hf : (↑S : Set α).InjOn (f ∘ e)) :
    symmDiffFold (S.image e) (fun x ↦ if P x then ({f x} : Finset β) else ∅) =
      (S.filter (fun a ↦ P (e a))).image (f ∘ e) := by
  classical
  refine symmDiffFold_eq_biUnion _ _ _ (fun _ _ h₁ _ h₂ hb₁ hb₂ ↦ ?_) (fun b ↦ ?_)
  · rcases Finset.mem_image.mp h₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨a₂, ha₂, rfl⟩
    split_ifs at hb₁ hb₂ <;> simp only [Finset.mem_singleton, Finset.notMem_empty] at hb₁ hb₂
    exact congrArg e (hf ha₁ ha₂ (hb₁.symm.trans hb₂))
  · simp only [Finset.mem_image, Finset.mem_filter]
    refine ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨e a, ⟨a, ha.1, rfl⟩, by simp [ha.2]⟩, ?_⟩
    rintro ⟨_, ⟨a, ha, rfl⟩, hb⟩; split_ifs at hb with hp
    exacts [⟨a, ⟨ha, hp⟩, (Finset.mem_singleton.mp hb).symm⟩, absurd hb (Finset.notMem_empty _)]
private lemma disjoint_image_physIdx_ancIdx (P : Finset (TorusSite Lx Ly))
    (A : Finset (BoundarySite Lx Ly)) :
    Disjoint (P.image (physIdx (Lx := Lx) (Ly := Ly))) (A.image ancIdx) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨p, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨s, _, hs⟩; exact physIdx_ne_ancIdx p s hs.symm

/-- Exact Pauli-word conjugation under `uFinish1Torus`. -/
theorem conjStarAlgAut_uFinish1Torus_pauliWord
    (sxP szP : Finset (TorusSite Lx Ly)) (sxA szA : Finset (BoundarySite Lx Ly)) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uFinish1Torus
      (pauliXProd (sxP.image physIdx ∪ sxA.image ancIdx) *
        pauliZProd (szP.image physIdx ∪ szA.image ancIdx)) =
      pauliXProd (sxP.image physIdx ∪
          (symmDiff sxA (torusBoundarySites.filter (fun s ↦ s.1 ∈ sxP))).image ancIdx) *
        pauliZProd ((symmDiff szP (szA.image Subtype.val)).image physIdx ∪ szA.image ancIdx) := by
  classical
  let sx := sxP.image (physIdx (Lx := Lx) (Ly := Ly)) ∪ sxA.image ancIdx
  let sz := szP.image (physIdx (Lx := Lx) (Ly := Ly)) ∪ szA.image ancIdx
  have hmem_sx : ∀ s : BoundarySite Lx Ly, physIdx s.1 ∈ sx ↔ s.1 ∈ sxP :=
    fun s ↦ by simp [sx, Finset.mem_union, Finset.mem_image]
  have hmem_sz : ∀ s : BoundarySite Lx Ly, ancIdx s ∈ sz ↔ s ∈ szA :=
    fun s ↦ by simp [sz, Finset.mem_union, Finset.mem_image]
  have hfoldX : symmDiffFold torusFinish1Edges
      (fun e ↦ if e.1 ∈ sx then ({e.2} : Finset (ExtQubit Lx Ly)) else ∅) =
      (torusBoundarySites.filter (fun s ↦ s.1 ∈ sxP)).image ancIdx := by
    rw [torusFinish1Edges_def, symmDiffFold_image_ite _ (fun s : BoundarySite Lx Ly ↦
        (physIdx s.1, ancIdx s)) (·.1 ∈ sx) Prod.snd fun _ _ _ _ h ↦ ancIdx_inj.mp h]
    congr 1; ext s; simp [hmem_sx]
  have hfoldZ : symmDiffFold torusFinish1Edges
      (fun e ↦ if e.2 ∈ sz then ({e.1} : Finset (ExtQubit Lx Ly)) else ∅) =
      (szA.image Subtype.val).image physIdx := by
    rw [torusFinish1Edges_def, symmDiffFold_image_ite _ (fun s : BoundarySite Lx Ly ↦
        (physIdx s.1, ancIdx s)) (·.2 ∈ sz) Prod.fst
      fun _ _ _ _ h ↦ Subtype.ext (physIdx_inj.mp h)]
    ext b; simp only [Finset.mem_image, Finset.mem_filter, Function.comp_apply,
      mem_torusBoundarySites, true_and, hmem_sz]
    exact ⟨fun ⟨s, hs, hb⟩ ↦ ⟨s.1, ⟨s, hs, rfl⟩, hb⟩, fun ⟨_, ⟨s, hs, rfl⟩, hb⟩ ↦ ⟨s, hs, hb⟩⟩
  have hXeq : symmDiff sx ((torusBoundarySites.filter (fun s ↦ s.1 ∈ sxP)).image ancIdx) =
      sxP.image physIdx ∪ (symmDiff sxA (torusBoundarySites.filter (·.1 ∈ sxP))).image ancIdx := by
    ext k; rcases eq_physIdx_or_ancIdx (Lx := Lx) (Ly := Ly) k with ⟨q, rfl⟩ | ⟨s, rfl⟩ <;>
      simp [sx, Finset.mem_symmDiff, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  have hZeq : symmDiff sz ((szA.image Subtype.val).image physIdx) =
      (symmDiff szP (szA.image Subtype.val)).image physIdx ∪ szA.image ancIdx := by
    ext k; rcases eq_physIdx_or_ancIdx (Lx := Lx) (Ly := Ly) k with ⟨q, rfl⟩ | ⟨s, rfl⟩ <;>
      simp [sz, Finset.mem_symmDiff, Finset.mem_union, Finset.mem_image]
  rw [uFinish1Torus_def, conjStarAlgAut_cxDisjoint torusFinish1Edges torusFinish1Edges_htc sx sz,
    hfoldX, hfoldZ, hXeq, hZeq]

/-- `uFinish1Torus` maps `ancX s * extX s.1` back to `extX s.1` for every boundary site `s`. -/
theorem conjStarAlgAut_uFinish1Torus_ancX_mul_extX (s : BoundarySite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uFinish1Torus
      (ancX s * extX s.1) = extX s.1 := by
  classical
  have hlhs : ancX s * extX s.1 =
      pauliXProd (({s.1} : Finset _).image physIdx ∪ ({s} : Finset _).image ancIdx) *
        pauliZProd ((∅ : Finset _).image physIdx ∪ (∅ : Finset _).image ancIdx) := by
    rw [ancX_def, extX_def, ← pauliXProd_singleton, ← pauliXProd_singleton, pauliXProd_mul,
      (Finset.disjoint_singleton.mpr (ancIdx_ne_physIdx s s.1)).symmDiff_eq_sup, Finset.union_comm]
    simp
  have hf : torusBoundarySites.filter (fun t : BoundarySite Lx Ly ↦ t.1 ∈ ({s.1} : Finset _)) =
      {s} := by ext t; simp [mem_torusBoundarySites, Subtype.ext_iff, eq_comm]
  rw [hlhs, conjStarAlgAut_uFinish1Torus_pauliWord, hf]
  simp only [symmDiff_self, Finset.bot_eq_empty, Finset.image_empty, Finset.union_empty,
    pauliZProd_empty, mul_one, Finset.image_singleton, pauliXProd_singleton, ← extX_def]

/-- `uFinish1Torus` pairs `extX q` with `ancX` on `torusL0` and fixes it off `torusL0`. -/
theorem conjStarAlgAut_uFinish1Torus_extX (q : TorusSite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uFinish1Torus (extX q) =
      if h : q.1 = 0 ∨ q.2 = 0 then extX q * ancX ⟨q, h⟩ else extX q := by
  classical
  have h := conjStarAlgAut_uFinish1Torus_pauliWord (Lx := Lx) (Ly := Ly) {q} ∅ ∅ ∅
  simp only [Finset.image_singleton, Finset.image_empty, Finset.union_empty, pauliXProd_singleton,
    pauliZProd_empty, mul_one, ← extX_def, symmDiff_empty_l, symmDiff_empty_r] at h
  rw [h]; split_ifs with hq
  · have hf : torusBoundarySites.filter (fun s : BoundarySite Lx Ly ↦ s.1 ∈ ({q} : Finset _)) =
        {⟨q, hq⟩} := by ext s; simp [mem_torusBoundarySites, Subtype.ext_iff, eq_comm]
    rw [hf, Finset.image_singleton,
      ← (Finset.disjoint_singleton.mpr (physIdx_ne_ancIdx q ⟨q, hq⟩)).symmDiff_eq_sup,
      ← pauliXProd_mul, pauliXProd_singleton, pauliXProd_singleton, extX_def, ancX_def]
  · have hf : torusBoundarySites.filter (fun s : BoundarySite Lx Ly ↦ s.1 ∈ ({q} : Finset _)) =
        ∅ := Finset.filter_eq_empty_iff.mpr fun s _ hs ↦ hq ((Finset.mem_singleton.mp hs) ▸ s.2)
    rw [hf, Finset.image_empty, Finset.union_empty, pauliXProd_singleton, extX_def]

/-- `uFinish1Torus` fixes `extX q` for every bulk site `q ∉ torusL0`. -/
theorem conjStarAlgAut_uFinish1Torus_extX_notMem {q : TorusSite Lx Ly} (hq : q ∉ torusL0) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uFinish1Torus (extX q) =
      extX q := by
  rw [conjStarAlgAut_uFinish1Torus_extX, dite_eq_right (mt (mem_torusL0 q).mpr hq)]

/-- `uFinish1Torus` maps `extX s.1` to `extX s.1 * ancX s` for every boundary site `s`. -/
theorem conjStarAlgAut_uFinish1Torus_extX_boundary (s : BoundarySite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uFinish1Torus (extX s.1) =
      extX s.1 * ancX s := by
  rw [conjStarAlgAut_uFinish1Torus_extX, dite_eq_left s.2]

/-- Conjugation of an arbitrary mixed Pauli-$Z$ string under `uFinish1Torus`. -/
theorem conjStarAlgAut_uFinish1Torus_pauliZProd
    (szP : Finset (TorusSite Lx Ly)) (szA : Finset (BoundarySite Lx Ly)) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uFinish1Torus
      (pauliZProd (szP.image physIdx ∪ szA.image ancIdx)) =
      pauliZProd ((symmDiff szP (szA.image Subtype.val)).image physIdx ∪ szA.image ancIdx) := by
  have h := conjStarAlgAut_uFinish1Torus_pauliWord (Lx := Lx) (Ly := Ly) ∅ szP ∅ szA
  simpa only [Finset.image_empty, Finset.empty_union,
    Finset.filter_eq_empty_iff.mpr fun _ _ ↦ Finset.notMem_empty _,
    symmDiff_empty_r, pauliXProd_empty, one_mul] using h

/-- Every ancilla site in `startCzAncNb q` lies inside `plaquetteCorners (q - (1, 1))`. -/
theorem startCzAncNb_image_subset_plaquetteCorners (q : TorusSite Lx Ly) :
    (startCzAncNb (Lx := Lx) (Ly := Ly) q).image Subtype.val ⊆ plaquetteCorners (q - (1, 1)) := by
  intro p hp; rcases Finset.mem_image.mp hp with ⟨s, hs, rfl⟩
  rw [startCzAncNb_def, Finset.mem_filter, startCzPhysNb_def] at hs
  rw [mem_plaquetteCorners,
    show q - ((1 : ZMod Lx), (1 : ZMod Ly)) + (1, 0) = q - (0, 1) by
      ext <;> simp [sub_eq_add_neg, add_assoc],
    show q - ((1 : ZMod Lx), (1 : ZMod Ly)) + (0, 1) = q - (1, 0) by
      ext <;> simp [sub_eq_add_neg, add_assoc],
    show q - ((1 : ZMod Lx), (1 : ZMod Ly)) + (1, 1) = q by ext <;> simp]
  have hq := hs.2; split_ifs at hq with h0 hy0 <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  · rcases hq with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl (by rw [h0]; ext <;> simp)))
    · exact Or.inr (Or.inl (by rw [h0]; ext <;> simp))
    · exact Or.inl (by rw [h0]; ext <;> simp)
  · rcases hq with rfl | rfl <;>
      [exact Or.inr (Or.inl (by ext <;> simp [hy0])); exact Or.inl (by ext <;> simp [hy0])]
  · have hx0 : s.1.1 = 0 := s.2.resolve_right hy0
    rcases hq with rfl | rfl <;>
      [exact Or.inr (Or.inr (Or.inl (by ext <;> simp [hx0]))); exact Or.inl (by ext <;> simp [hx0])]

/-- After `uFinish1Torus * (uBulkTorus * uStartTorus)`, every `extPlaquette q` maps to `extX q`. -/
theorem conjStarAlgAut_uFinish1Torus_uBulk_uStart_extPlaquette (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    (q : TorusSite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uFinish1Torus * (uBulkTorus * uStartTorus)) (extPlaquette q) = extX q := by
  rw [conjStarAlgAut_mul_apply, conjStarAlgAut_uBulkTorus_uStartTorus_extPlaquette hLy hLxLy q]
  split_ifs with hq
  · exact conjStarAlgAut_uFinish1Torus_ancX_mul_extX ⟨q, hq⟩
  · exact conjStarAlgAut_uFinish1Torus_extX_notMem (mt (mem_torusL0 q).mp hq)

/-- After `uFinish1Torus * (uBulkTorus * uStartTorus)`, `extX q` maps to
`extBarePlaquette (q - (1, 1)) * pauliZProd ((startCzAncNb q).image ancIdx)`. -/
theorem conjStarAlgAut_uFinish1Torus_uBulk_uStart_extX (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    (q : TorusSite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uFinish1Torus * (uBulkTorus * uStartTorus)) (extX q) =
      extBarePlaquette (q - (1, 1)) * pauliZProd ((startCzAncNb q).image ancIdx) := by
  classical
  rw [conjStarAlgAut_mul_apply, conjStarAlgAut_uBulkTorus_uStartTorus_extX hLy hLxLy q]
  let szP := plaquetteCorners (q - (1, 1)) \ (startCzAncNb q).image Subtype.val
  let szA := startCzAncNb (Lx := Lx) (Ly := Ly) q
  have hsym : symmDiff szP (szA.image Subtype.val) = plaquetteCorners (q - (1, 1)) := by
    rw [Disjoint.symmDiff_eq_sup disjoint_sdiff_self_left]
    exact Finset.sdiff_union_of_subset (startCzAncNb_image_subset_plaquetteCorners q)
  rw [pauliZProd_mul, (disjoint_image_physIdx_ancIdx szP szA).symmDiff_eq_sup,
    conjStarAlgAut_uFinish1Torus_pauliZProd, hsym,
    ← (disjoint_image_physIdx_ancIdx (plaquetteCorners (q - (1, 1))) szA).symmDiff_eq_sup,
    ← pauliZProd_mul, ← extBarePlaquette_eq_pauliZProd]

private lemma uFinish1Torus_extX_pair (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) {q p : TorusSite Lx Ly}
    {a b : BoundarySite Lx Ly} (hab : a ≠ b) (hp : q - (1, 1) = p)
    (hnb : startCzAncNb (Lx := Lx) (Ly := Ly) q = {b, a}) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uFinish1Torus * (uBulkTorus * uStartTorus)) (extX q) =
      extBarePlaquette p * ancZ a * ancZ b := by
  rw [conjStarAlgAut_uFinish1Torus_uBulk_uStart_extX hLy hLxLy, hp, hnb, Finset.pair_comm,
    Finset.image_insert, Finset.image_singleton,
    pauliZProd_insert_notMem (by simpa [ancIdx_inj] using hab), pauliZProd_singleton,
    ancZ_def, ancZ_def, mul_assoc]

/-- Repaired boundary coupling for `(1, 1)` before `uFinish2Torus`
(`eq:ancilla_coupling_b4_Uf_1`, L3110). -/
theorem conjStarAlgAut_uFinish1Torus_uBulk_uStart_extX_11 (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uFinish1Torus * (uBulkTorus * uStartTorus)) (extX (1, 1)) =
      extBarePlaquette (0, 0) * ancZ ⟨(0, 0), Or.inl rfl⟩ * ancZ ⟨(1, 0), Or.inr rfl⟩ *
        ancZ ⟨(0, 1), Or.inl rfl⟩ := by
  have hx1 : (1 : ZMod Lx) ≠ 0 := zmod_one_ne (by omega)
  have hy1 : (1 : ZMod Ly) ≠ 0 := zmod_one_ne (by omega)
  rw [conjStarAlgAut_uFinish1Torus_uBulk_uStart_extX hLy hLxLy,
    show ((1 : ZMod Lx), (1 : ZMod Ly)) - (1, 1) = (0, 0) by ext <;> simp,
    startCzAncNb_11 (by omega) hLy, Finset.image_insert, Finset.image_insert,
    Finset.image_singleton, pauliZProd_insert_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, ancIdx_inj, Subtype.ext_iff, Prod.ext_iff]
      rintro (⟨h, _⟩ | ⟨_, h⟩); exacts [hx1 h.symm, hy1 h.symm]),
    pauliZProd_insert_notMem (by
      simp only [Finset.mem_singleton, ancIdx_inj, Subtype.ext_iff, Prod.ext_iff]
      exact fun h ↦ hx1 h.1),
    pauliZProd_singleton, ← ancZ_def, ← ancZ_def, ← ancZ_def, mul_assoc, mul_assoc]

/-- Boundary coupling for `(0, 0)` before `uFinish2Torus`: no ancilla couplings. -/
theorem conjStarAlgAut_uFinish1Torus_uBulk_uStart_extX_00 (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uFinish1Torus * (uBulkTorus * uStartTorus)) (extX (0, 0)) =
      extBarePlaquette (-1, -1) := by
  rw [conjStarAlgAut_uFinish1Torus_uBulk_uStart_extX hLy hLxLy,
    show ((0 : ZMod Lx), (0 : ZMod Ly)) - (1, 1) = (-1, -1) by ext <;> simp,
    startCzAncNb_00 (by omega) hLy, Finset.image_empty, pauliZProd_empty, mul_one]

/-- Repaired boundary coupling along `(k + 1, 1)` (`k ≠ 0, k + 1 ≠ 0`) before `uFinish2Torus`
(`eq:ancilla_coupling_b4_Uf_2`, L3111). -/
theorem conjStarAlgAut_uFinish1Torus_uBulk_uStart_extX_x1 (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    {k : ZMod Lx} (hk0 : k ≠ 0) (hk1 : k + 1 ≠ 0) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uFinish1Torus * (uBulkTorus * uStartTorus)) (extX (k + 1, 1)) =
      extBarePlaquette (k, 0) * ancZ ⟨(k, 0), Or.inr rfl⟩ * ancZ ⟨(k + 1, 0), Or.inr rfl⟩ :=
  uFinish1Torus_extX_pair hLy hLxLy (fun h ↦ zmod_one_ne (n := Lx) (by omega)
      (left_eq_add.mp (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).1))
    (by ext <;> simp) (by rw [startCzAncNb_x1 (by omega) hLy hk1 (fun h ↦ hk0
      (by linear_combination h)), add_sub_cancel_right])

/-- Boundary coupling at `(0, 1)` before `uFinish2Torus`. -/
theorem conjStarAlgAut_uFinish1Torus_uBulk_uStart_extX_01 (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uFinish1Torus * (uBulkTorus * uStartTorus)) (extX (0, 1)) =
      extBarePlaquette (-1, 0) * ancZ ⟨(-1, 0), Or.inr rfl⟩ * ancZ ⟨(0, 0), Or.inl rfl⟩ :=
  uFinish1Torus_extX_pair hLy hLxLy (fun h ↦ zmod_one_ne (n := Lx) (by omega)
      (neg_eq_zero.mp (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).1))
    (by ext <;> simp) (startCzAncNb_01 (by omega) hLy)

/-- Repaired boundary coupling along `(1, k + 1)` (`k ≠ 0, k + 1 ≠ 0`) before `uFinish2Torus`
(`eq:ancilla_coupling_b4_Uf_3`, L3112). -/
theorem conjStarAlgAut_uFinish1Torus_uBulk_uStart_extX_1y (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    {k : ZMod Ly} (hk0 : k ≠ 0) (hk1 : k + 1 ≠ 0) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uFinish1Torus * (uBulkTorus * uStartTorus)) (extX (1, k + 1)) =
      extBarePlaquette (0, k) * ancZ ⟨(0, k), Or.inl rfl⟩ * ancZ ⟨(0, k + 1), Or.inl rfl⟩ :=
  uFinish1Torus_extX_pair hLy hLxLy (fun h ↦ zmod_one_ne (n := Ly) (by omega)
      (left_eq_add.mp (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).2))
    (by ext <;> simp) (by rw [startCzAncNb_1y (by omega) hLy hk1 (fun h ↦ hk0
      (by linear_combination h)), add_sub_cancel_right])

/-- Boundary coupling at `(1, 0)` before `uFinish2Torus`. -/
theorem conjStarAlgAut_uFinish1Torus_uBulk_uStart_extX_10 (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uFinish1Torus * (uBulkTorus * uStartTorus)) (extX (1, 0)) =
      extBarePlaquette (0, -1) * ancZ ⟨(0, -1), Or.inl rfl⟩ * ancZ ⟨(0, 0), Or.inl rfl⟩ :=
  uFinish1Torus_extX_pair hLy hLxLy (fun h ↦ zmod_one_ne (n := Ly) (by omega)
      (neg_eq_zero.mp (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).2))
    (by ext <;> simp) (startCzAncNb_10 (by omega) hLy)

end Finish1TorusAction

section Finish2TorusAndFullDuality

private noncomputable abbrev ancFst (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (k : ℕ) : ExtQubit Lx Ly :=
  ancIdx ⟨((k : ZMod Lx), 0), Or.inr rfl⟩
private noncomputable abbrev ancSnd (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (k : ℕ) : ExtQubit Lx Ly :=
  ancIdx ⟨(0, (k : ZMod Ly)), Or.inl rfl⟩

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
private lemma ancFst_injOn : Set.InjOn (ancFst Lx Ly) (Set.Icc (2 - 1) Lx) :=
  fun _ ha _ hb heq ↦ zmod_natCast_injOn_Icc (by omega) le_rfl ha hb
    (Prod.ext_iff.mp (Subtype.ext_iff.mp (ancIdx_inj.mp heq))).1
private lemma ancSnd_injOn : Set.InjOn (ancSnd Lx Ly) (Set.Icc (2 - 1) Ly) :=
  fun _ ha _ hb heq ↦ zmod_natCast_injOn_Icc (by omega) le_rfl ha hb
    (Prod.ext_iff.mp (Subtype.ext_iff.mp (ancIdx_inj.mp heq))).2
private lemma ancFst_top : ancFst Lx Ly Lx = ancIdx ⟨(0, 0), Or.inl rfl⟩ := by simp
private lemma ancSnd_top : ancSnd Lx Ly Ly = ancIdx ⟨(0, 0), Or.inl rfl⟩ := by simp
private lemma ancFst_eq_ancSnd_iff {i j : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ Lx)
    (hj1 : 1 ≤ j) (hj2 : j ≤ Ly) : ancFst Lx Ly i = ancSnd Lx Ly j ↔ i = Lx ∧ j = Ly := by
  simp only [ancIdx_inj, Subtype.ext_iff, Prod.ext_iff, zmod_natCast_eq_zero_iff_of_Icc hi1 hi2,
    eq_comm (a := (0 : ZMod Ly)), zmod_natCast_eq_zero_iff_of_Icc hj1 hj2]

private lemma cxStaircaseZSet_pair_succ {n a b r : ℕ} (ha : 1 ≤ a) (f : ℕ → Fin n)
    (hinj : Set.InjOn f (Set.Icc (a - 1) b)) (hr1 : a - 1 ≤ r) (hr2 : r < b) :
    cxStaircaseZSet a b f {f (r + 1), f r} = {f r} := by
  rw [cxStaircaseZSet_pair ha f hinj hr1 hr2 fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.elim (fun h' ↦ Or.inr (hinj hj ⟨by omega, hr2⟩ h'))
        (fun h' ↦ Or.inl (hinj hj ⟨hr1, hr2.le⟩ h')),
      fun h ↦ h.elim (fun h' ↦ Or.inr (congrArg f h')) (fun h' ↦ Or.inl (congrArg f h'))⟩,
    Finset.erase_insert fun h ↦ by
      have := hinj ⟨by omega, hr2⟩ ⟨hr1, hr2.le⟩ (Finset.mem_singleton.mp h); omega]

private lemma conjStarAlgAut_uFinish2Torus_pauliZProd (sz : Finset (ExtQubit Lx Ly)) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uFinish2Torus
      (pauliZProd sz) =
      pauliZProd (if ancIdx ⟨(0, 0), Or.inl rfl⟩ ∈
          cxStaircaseZSet 2 Ly (ancSnd Lx Ly) (cxStaircaseZSet 2 Lx (ancFst Lx Ly) sz) then
        symmDiff (cxStaircaseZSet 2 Ly (ancSnd Lx Ly) (cxStaircaseZSet 2 Lx (ancFst Lx Ly) sz))
          ((torusBoundarySites.filter (fun s : BoundarySite Lx Ly ↦ s.1 ≠ (0, 0))).image ancIdx)
      else cxStaircaseZSet 2 Ly (ancSnd Lx Ly) (cxStaircaseZSet 2 Lx (ancFst Lx Ly) sz)) := by
  classical
  rw [uFinish2Torus_def, conjStarAlgAut_mul_apply, conjStarAlgAut_mul_apply]
  conv_lhs => arg 2; arg 2; rw [show pauliZProd sz = pauliXProd ∅ * pauliZProd sz by simp]
  rw [conjStarAlgAut_cxStaircase (by omega) _ ancFst_injOn,
    cxStaircaseXSet_of_disjoint _ (fun _ _ ↦ Finset.notMem_empty _),
    conjStarAlgAut_cxStaircase (by omega) _ ancSnd_injOn,
    cxStaircaseXSet_of_disjoint _ (fun _ _ ↦ Finset.notMem_empty _),
    conjStarAlgAut_cxDisjoint torusFinish2StarEdges torusFinish2StarEdges_htc,
    symmDiffFold_eq_empty _ _ (fun _ _ ↦ by simp), symmDiff_empty_l, pauliXProd_empty, one_mul,
    congr_arg pauliZProd ?_]
  rw [torusFinish2StarEdges_def, symmDiffFold_image_ite _ (fun s : BoundarySite Lx Ly ↦
      (ancIdx s, ancIdx ⟨(0, 0), Or.inl rfl⟩)) (·.2 ∈ _) Prod.fst fun _ _ _ _ h ↦ ancIdx_inj.mp h]
  split_ifs with ha0
  · congr 2; ext s; simp [ha0]
  · simp [ha0, symmDiff_empty_r]

private lemma conjStarAlgAut_uFinish2Torus_ancFst_pair {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < Lx) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uFinish2Torus
      (pauliZProd {ancFst Lx Ly (r + 1), ancFst Lx Ly r}) = pauliZProd {ancFst Lx Ly r} := by
  have h2 : cxStaircaseZSet 2 Ly (ancSnd Lx Ly) {ancFst Lx Ly r} = {ancFst Lx Ly r} :=
    cxStaircaseZSet_of_disjoint (by omega) (ancSnd Lx Ly) ancSnd_injOn fun j hj h ↦ by
      have := (ancFst_eq_ancSnd_iff hr1 hr2.le hj.1 hj.2).mp (Finset.mem_singleton.mp h).symm
      omega
  have ha0 : ancIdx (Lx := Lx) (Ly := Ly) ⟨(0, 0), Or.inl rfl⟩ ∉ ({ancFst Lx Ly r} : Finset _) := by
    rw [Finset.mem_singleton, ← ancFst_top]; intro h
    have := ancFst_injOn ⟨by omega, le_rfl⟩ ⟨hr1, hr2.le⟩ h; omega
  rw [conjStarAlgAut_uFinish2Torus_pauliZProd,
    cxStaircaseZSet_pair_succ (by omega) (ancFst Lx Ly) ancFst_injOn hr1 hr2, h2,
    ite_eq_right_iff.mpr fun h ↦ absurd h ha0]

private lemma conjStarAlgAut_uFinish2Torus_ancSnd_pair {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uFinish2Torus
      (pauliZProd {ancSnd Lx Ly (r + 1), ancSnd Lx Ly r}) = pauliZProd {ancSnd Lx Ly r} := by
  have h1 : cxStaircaseZSet 2 Lx (ancFst Lx Ly) {ancSnd Lx Ly (r + 1), ancSnd Lx Ly r} =
      {ancSnd Lx Ly (r + 1), ancSnd Lx Ly r} := by
    have := NeZero.pos Lx
    by_cases htop : r + 1 = Ly
    · refine cxStaircaseZSet_singleton_top (by omega) (ancFst Lx Ly) ancFst_injOn fun j hj ↦ ?_
      simp only [htop, ancSnd_top, ← ancFst_top, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim (fun h' ↦ ancFst_injOn hj ⟨by omega, le_rfl⟩ h')
          (fun h' ↦ absurd ((ancFst_eq_ancSnd_iff hj.1 hj.2 hr1 hr2.le).mp h').2 (by omega)),
        fun h ↦ Or.inl (congrArg _ h)⟩
    · refine cxStaircaseZSet_of_disjoint (by omega) (ancFst Lx Ly) ancFst_injOn fun j hj ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ by have := (ancFst_eq_ancSnd_iff hj.1 hj.2 (by omega) hr2).mp h; omega,
        fun h ↦ by have := (ancFst_eq_ancSnd_iff hj.1 hj.2 hr1 hr2.le).mp h; omega⟩
  have ha0 : ancIdx (Lx := Lx) (Ly := Ly) ⟨(0, 0), Or.inl rfl⟩ ∉ ({ancSnd Lx Ly r} : Finset _) := by
    rw [Finset.mem_singleton, ← ancSnd_top]; intro h
    have := ancSnd_injOn ⟨by omega, le_rfl⟩ ⟨hr1, hr2.le⟩ h; omega
  rw [conjStarAlgAut_uFinish2Torus_pauliZProd, h1,
    cxStaircaseZSet_pair_succ (by omega) (ancSnd Lx Ly) ancSnd_injOn hr1 hr2,
    ite_eq_right_iff.mpr fun h ↦ absurd h ha0]

/-- `uFinish2Torus` acts solely on ancilla qubits and fixes every physical Pauli word. -/
theorem conjStarAlgAut_uFinish2Torus_physPauliWord (sxP szP : Finset (TorusSite Lx Ly)) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uFinish2Torus
      (pauliXProd (sxP.image physIdx) * pauliZProd (szP.image physIdx)) =
      pauliXProd (sxP.image physIdx) * pauliZProd (szP.image physIdx) := by
  have hnp : ∀ s : BoundarySite Lx Ly,
      ancIdx s ∉ sxP.image physIdx ∧ ancIdx s ∉ szP.image physIdx :=
    fun s ↦ by simp [Finset.mem_image]
  rw [uFinish2Torus_def, conjStarAlgAut_mul_apply, conjStarAlgAut_mul_apply,
    conjStarAlgAut_cxStaircase (by omega) _ ancFst_injOn,
    cxStaircaseXSet_of_disjoint _ (fun _ _ ↦ (hnp _).1),
    cxStaircaseZSet_of_disjoint (by omega) _ ancFst_injOn (fun _ _ ↦ (hnp _).2),
    conjStarAlgAut_cxStaircase (by omega) _ ancSnd_injOn,
    cxStaircaseXSet_of_disjoint _ (fun _ _ ↦ (hnp _).1),
    cxStaircaseZSet_of_disjoint (by omega) _ ancSnd_injOn (fun _ _ ↦ (hnp _).2),
    conjStarAlgAut_cxDisjoint torusFinish2StarEdges torusFinish2StarEdges_htc,
    symmDiffFold_eq_empty _ _ (fun e he ↦ by
      rw [torusFinish2StarEdges_def] at he
      rcases Finset.mem_image.mp he with ⟨s, _, rfl⟩; simp [(hnp s).1]),
    symmDiffFold_eq_empty _ _ (fun e he ↦ by
      rw [torusFinish2StarEdges_def] at he
      rcases Finset.mem_image.mp he with ⟨_, _, rfl⟩; simp [(hnp ⟨(0, 0), Or.inl rfl⟩).2]),
    symmDiff_empty_r, symmDiff_empty_r]

/-- `uFinish2Torus` fixes `extX q` for every site `q`. -/
theorem conjStarAlgAut_uFinish2Torus_extX (q : TorusSite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uFinish2Torus (extX q) =
      extX q := by
  simpa only [Finset.image_singleton, Finset.image_empty, pauliXProd_singleton, pauliZProd_empty,
    mul_one, ← extX_def] using conjStarAlgAut_uFinish2Torus_physPauliWord {q} ∅

/-- `uFinish2Torus` fixes `extBarePlaquette q` for every site `q`. -/
theorem conjStarAlgAut_uFinish2Torus_extBarePlaquette (q : TorusSite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uFinish2Torus
      (extBarePlaquette q) = extBarePlaquette q := by
  simpa only [Finset.image_empty, pauliXProd_empty, one_mul, ← extBarePlaquette_eq_pauliZProd]
    using conjStarAlgAut_uFinish2Torus_physPauliWord ∅ (plaquetteCorners q)

private lemma uFinish2Torus_ancSnd_step {q : TorusSite Lx Ly} {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < Ly)
    (y0 y1 : ZMod Ly) (htop : ancSnd Lx Ly (r + 1) = ancIdx ⟨(0, y0), Or.inl rfl⟩)
    (hbot : ancSnd Lx Ly r = ancIdx ⟨(0, y1), Or.inl rfl⟩)
    (hnb : startCzAncNb (Lx := Lx) (Ly := Ly) q =
      {⟨(0, y0), Or.inl rfl⟩, ⟨(0, y1), Or.inl rfl⟩}) (hq : q - (1, 1) = (0, y1)) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uFinish2Torus
      (pauliZProd ((startCzAncNb q).image ancIdx)) = ancZOpt (q - (1, 1)) := by
  rw [hnb, Finset.image_insert, Finset.image_singleton, ← htop, ← hbot,
    conjStarAlgAut_uFinish2Torus_ancSnd_pair hr1 hr2, hbot, pauliZProd_singleton, ← ancZ_def, hq,
    ancZOpt_of_mem (.inl rfl)]

private lemma uFinish2Torus_ancFst_step {q : TorusSite Lx Ly} {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < Lx)
    (x0 x1 : ZMod Lx) (htop : ancFst Lx Ly (r + 1) = ancIdx ⟨(x0, 0), Or.inr rfl⟩)
    (hbot : ancFst Lx Ly r = ancIdx ⟨(x1, 0), Or.inr rfl⟩)
    (hnb : startCzAncNb (Lx := Lx) (Ly := Ly) q =
      {⟨(x0, 0), Or.inr rfl⟩, ⟨(x1, 0), Or.inr rfl⟩}) (hq : q - (1, 1) = (x1, 0)) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uFinish2Torus
      (pauliZProd ((startCzAncNb q).image ancIdx)) = ancZOpt (q - (1, 1)) := by
  rw [hnb, Finset.image_insert, Finset.image_singleton, ← htop, ← hbot,
    conjStarAlgAut_uFinish2Torus_ancFst_pair hr1 hr2, hbot, pauliZProd_singleton, ← ancZ_def, hq,
    ancZOpt_of_mem (.inr rfl)]

/-- `uFinish2Torus` maps `pauliZProd ((startCzAncNb q).image ancIdx)` to `ancZOpt (q - (1, 1))`. -/
theorem conjStarAlgAut_uFinish2Torus_startCzAncNb (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (q : TorusSite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uFinish2Torus
      (pauliZProd ((startCzAncNb q).image ancIdx)) = ancZOpt (q - (1, 1)) := by
  classical
  by_cases hq1 : q.1 = 1 <;> by_cases hq2 : q.2 = 1
  · have hq : q = (1, 1) := Prod.ext hq1 hq2; subst hq
    let sz₀ := ({ancFst Lx Ly Lx, ancFst Lx Ly 1, ancSnd Lx Ly 1} : Finset (ExtQubit Lx Ly))
    have h1p : ancFst Lx Ly 1 = ancIdx ⟨(1, 0), Or.inr rfl⟩ := by simp
    have h2p : ancSnd Lx Ly 1 = ancIdx ⟨(0, 1), Or.inl rfl⟩ := by simp
    have hsz₀ : (startCzAncNb (Lx := Lx) (Ly := Ly) (1, 1)).image ancIdx = sz₀ := by
      rw [startCzAncNb_11 hLx hLy, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
        ← ancFst_top, ← h1p, ← h2p]
    have h1 : cxStaircaseZSet 2 Lx (ancFst Lx Ly) sz₀ =
        {ancFst Lx Ly 1, ancSnd Lx Ly 1} ∪ (Finset.Ico 2 Lx).image (ancFst Lx Ly) := by
      rw [cxStaircaseZSet_base_top (by omega) (by omega) (ancFst Lx Ly) ancFst_injOn
          (fun j hj ↦ ?_),
        Finset.erase_insert fun h ↦ by
          rcases Finset.mem_insert.mp h with h' | h'
          · have := ancFst_injOn ⟨by omega, le_rfl⟩ ⟨le_rfl, by omega⟩ h'; omega
          · have := (ancFst_eq_ancSnd_iff (by omega) le_rfl le_rfl (by omega)).mp
              (Finset.mem_singleton.mp h'); omega]
      simp only [sz₀, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, fun h ↦ h.elim (fun h' ↦ Or.inr (Or.inl (congrArg _ h')))
        (fun h' ↦ Or.inl (congrArg _ h'))⟩
      rintro (h | h | h)
      · exact Or.inr (ancFst_injOn hj ⟨by omega, le_rfl⟩ h)
      · exact Or.inl (ancFst_injOn hj ⟨by omega, by omega⟩ h)
      · exact absurd ((ancFst_eq_ancSnd_iff hj.1 hj.2 le_rfl (by omega)).mp h).2 (by omega)
    have h2 : cxStaircaseZSet 2 Ly (ancSnd Lx Ly)
        ({ancFst Lx Ly 1, ancSnd Lx Ly 1} ∪ (Finset.Ico 2 Lx).image (ancFst Lx Ly)) =
        ({ancFst Lx Ly 1, ancSnd Lx Ly 1} ∪ (Finset.Ico 2 Lx).image (ancFst Lx Ly)) ∪
          (Finset.Icc 2 Ly).image (ancSnd Lx Ly) :=
      cxStaircaseZSet_base (by omega) (ancSnd Lx Ly) ancSnd_injOn fun j hj ↦ by
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_Ico]
        refine ⟨?_, fun h ↦ Or.inl (Or.inr (congrArg _ h))⟩
        rintro ((h | h) | ⟨i, hi, h⟩)
        · exact absurd ((ancFst_eq_ancSnd_iff le_rfl (by omega) hj.1 hj.2).mp h.symm).1 (by omega)
        · exact ancSnd_injOn hj ⟨le_rfl, by omega⟩ h
        · exact absurd ((ancFst_eq_ancSnd_iff (by omega) hi.2.le hj.1 hj.2).mp h).1 (by omega)
    have hall : ({ancFst Lx Ly 1, ancSnd Lx Ly 1} ∪ (Finset.Ico 2 Lx).image (ancFst Lx Ly)) ∪
        (Finset.Icc 2 Ly).image (ancSnd Lx Ly) =
        (torusBoundarySites (Lx := Lx) (Ly := Ly)).image ancIdx := by
      ext k; rcases eq_physIdx_or_ancIdx (Lx := Lx) (Ly := Ly) k with ⟨_, rfl⟩ | ⟨s, rfl⟩; · simp
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_Ico, Finset.mem_Icc, mem_torusBoundarySites, true_and, ancIdx_inj, exists_eq,
        iff_true]
      by_cases hy0 : s.1.2 = 0
      · by_cases hx0 : s.1.1 = 0
        · exact Or.inr ⟨Ly, ⟨by omega, le_rfl⟩, by simp [Subtype.ext_iff, Prod.ext_iff, hx0, hy0]⟩
        · by_cases hx1' : s.1.1 = 1
          · exact Or.inl (Or.inl (Or.inl (by simp [Subtype.ext_iff, Prod.ext_iff, hx1', hy0])))
          · exact Or.inl (Or.inr ⟨s.1.1.val, ⟨zmod_two_le_val hx0 hx1', ZMod.val_lt _⟩,
              by simp [Subtype.ext_iff, Prod.ext_iff, hy0]⟩)
      · have hx0 : s.1.1 = 0 := s.2.resolve_right hy0
        by_cases hy1' : s.1.2 = 1
        · exact Or.inl (Or.inl (Or.inr (by simp [Subtype.ext_iff, Prod.ext_iff, hx0, hy1'])))
        · exact Or.inr ⟨s.1.2.val, ⟨zmod_two_le_val hy0 hy1', (ZMod.val_lt _).le⟩,
            by simp [Subtype.ext_iff, Prod.ext_iff, hx0]⟩
    have hsym0 : symmDiff (torusBoundarySites (Lx := Lx) (Ly := Ly))
        (torusBoundarySites.filter (fun s : BoundarySite Lx Ly ↦ s.1 ≠ (0, 0))) =
        {⟨(0, 0), Or.inl rfl⟩} := by
      ext s; by_cases hs : s.1 = (0, 0) <;>
        simp [Finset.mem_symmDiff, mem_torusBoundarySites, hs, Subtype.ext_iff]
    rw [hsz₀, conjStarAlgAut_uFinish2Torus_pauliZProd, h1, h2, hall,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_image_of_mem _ (mem_torusBoundarySites _)) h,
      symmDiff_image (ancIdx_injective Lx Ly), hsym0, Finset.image_singleton, pauliZProd_singleton,
      ← ancZ_def, show ((1 : ZMod Lx), (1 : ZMod Ly)) - (1, 1) = (0, 0) by ext <;> simp,
      ancZOpt_of_mem (Or.inl rfl)]
  · by_cases hy0 : q.2 = 0
    · have hq : q = (1, 0) := Prod.ext hq1 hy0; subst hq
      exact uFinish2Torus_ancSnd_step (r := Ly - 1) (by omega) (by omega) 0 (-1)
        (by rw [show Ly - 1 + 1 = Ly by omega, ancSnd_top])
        (by simp [zmod_natCast_sub_one (n := Ly) (by omega)]) (startCzAncNb_10 hLx hLy)
        (by ext <;> simp)
    · have hq : q = (1, q.2) := Prod.ext hq1 rfl
      obtain ⟨hr1, _, hradd, hrcast, hqcast⟩ := zmod_val_sub_one_add_one hy0 hq2
      exact uFinish2Torus_ancSnd_step hr1 (by omega) q.2 (q.2 - 1) (by simp [hradd, hqcast])
        (by simp [hrcast]) (by rw [hq, startCzAncNb_1y hLx hLy hy0 hq2]) (by ext <;> simp [hq1])
  · by_cases hx0 : q.1 = 0
    · have hq : q = (0, 1) := Prod.ext hx0 hq2; subst hq
      exact uFinish2Torus_ancFst_step (r := Lx - 1) (by omega) (by omega) 0 (-1)
        (by rw [show Lx - 1 + 1 = Lx by omega, ancFst_top])
        (by simp [zmod_natCast_sub_one (n := Lx) (by omega)]) (startCzAncNb_01 hLx hLy)
        (by ext <;> simp)
    · have hq : q = (q.1, 1) := Prod.ext rfl hq2
      obtain ⟨hr1, _, hradd, hrcast, hqcast⟩ := zmod_val_sub_one_add_one hx0 hq1
      exact uFinish2Torus_ancFst_step hr1 (by omega) q.1 (q.1 - 1) (by simp [hradd, hqcast])
        (by simp [hrcast]) (by rw [hq, startCzAncNb_x1 hLx hLy hx0 hq1]) (by ext <;> simp [hq2])
  · have hnb : startCzAncNb (Lx := Lx) (Ly := Ly) q = ∅ := by
      ext s; simp only [startCzAncNb_def, Finset.mem_filter, mem_torusBoundarySites, true_and,
        startCzPhysNb_def, Finset.notMem_empty, iff_false]
      split_ifs
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl) <;> [exact hq1 rfl; exact hq2 rfl; exact hq1 rfl]
      · simp [Prod.ext_iff, hq2]
      · simp [Prod.ext_iff, hq1]
    rw [hnb, Finset.image_empty, pauliZProd_empty, map_one,
      ancZOpt_of_notMem (by simp [Prod.fst_sub, Prod.snd_sub, sub_eq_zero, hq1, hq2])]

/-- Main torus duality on `extPlaquette q` (`hLy : 3 ≤ Ly`, `hLxLy : Ly ≤ Lx`). -/
theorem conjStarAlgAut_uTorus_extPlaquette (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    (q : TorusSite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorus (extPlaquette q) =
      extX q := by
  rw [uTorus_def, uFinishTorus_def, mul_assoc, mul_assoc, conjStarAlgAut_mul_apply,
    conjStarAlgAut_uFinish1Torus_uBulk_uStart_extPlaquette hLy hLxLy q,
    conjStarAlgAut_uFinish2Torus_extX]

/-- Main torus duality on `extX q`: `uTorus` maps `extX q` to `extPlaquette (q - (1, 1))`. -/
theorem conjStarAlgAut_uTorus_extX (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (q : TorusSite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorus (extX q) =
      extPlaquette (q - (1, 1)) := by
  rw [uTorus_def, uFinishTorus_def, mul_assoc, mul_assoc, conjStarAlgAut_mul_apply,
    conjStarAlgAut_uFinish1Torus_uBulk_uStart_extX hLy hLxLy q, map_mul,
    conjStarAlgAut_uFinish2Torus_extBarePlaquette,
    conjStarAlgAut_uFinish2Torus_startCzAncNb (by omega) hLy q, ← extPlaquette_eq_mul_ancZOpt]

/-- Shifted-site form: `uTorus` maps `extX (q + (1, 1))` to `extPlaquette q`. -/
theorem conjStarAlgAut_uTorus_extX_add (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (q : TorusSite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorus
      (extX (q + (1, 1))) = extPlaquette q := by
  rw [conjStarAlgAut_uTorus_extX hLy hLxLy, add_sub_cancel_right]

/-- Full torus Xu–Moore duality under `uTorus` (`eqn:final_unitary_xm_torus`, L3124). -/
theorem conjStarAlgAut_uTorus_extXuMooreHam (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorus (extXuMooreHam g) =
      extXuMooreHam g⁻¹ :=
  map_extXuMooreHam_of_extAut
    (Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorus).toAlgEquiv.toAlgHom
    (conjStarAlgAut_uTorus_extPlaquette hLy hLxLy) (conjStarAlgAut_uTorus_extX_add hLy hLxLy) g

/-- Inverse-direction duality on `extX q`: `uTorusEM` maps `extX q` to `extPlaquette q`. -/
theorem conjStarAlgAut_uTorusEM_extX (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (q : TorusSite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorusEM (extX q) =
      extPlaquette q := by
  rw [uTorusEM_def, ← conjStarAlgAut_uTorus_extPlaquette hLy hLxLy q, conjStarAlgAut_star_conj]

/-- Inverse-direction duality on `extPlaquette q`: maps `extPlaquette q` to `extX (q + (1, 1))`. -/
theorem conjStarAlgAut_uTorusEM_extPlaquette (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    (q : TorusSite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorusEM (extPlaquette q) =
      extX (q + (1, 1)) := by
  rw [uTorusEM_def, ← conjStarAlgAut_uTorus_extX_add hLy hLxLy q, conjStarAlgAut_star_conj]

/-- Full torus Xu–Moore duality under `uTorusEM` (`eqn:unitary_implm_of_xm_duality`, L1917). -/
theorem conjStarAlgAut_uTorusEM_extXuMooreHam (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorusEM
      (extXuMooreHam g) = extXuMooreHam g⁻¹ := by
  rw [uTorusEM_def]
  conv_lhs => arg 2; rw [← inv_inv g, ← conjStarAlgAut_uTorus_extXuMooreHam hLy hLxLy g⁻¹]
  exact conjStarAlgAut_star_conj uTorus _

/-- `extBondAlgebra Lx Ly` is closed under conjugation by `uTorus`. -/
theorem uTorus_mem_extBondAlgebra (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    ∀ A ∈ extBondAlgebra Lx Ly,
      Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorus A ∈
        extBondAlgebra Lx Ly :=
  extBondAlgebra_closed_under_extAut
    (Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorus).toAlgEquiv.toAlgHom
    (conjStarAlgAut_uTorus_extPlaquette hLy hLxLy) (conjStarAlgAut_uTorus_extX_add hLy hLxLy)

/-- `extBondAlgebra Lx Ly` is closed under conjugation by `uTorusEM`. -/
theorem uTorusEM_mem_extBondAlgebra (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    ∀ A ∈ extBondAlgebra Lx Ly,
      Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorusEM A ∈
        extBondAlgebra Lx Ly := by
  intro A hA; rw [extBondAlgebra_def, extBondGenerators_def] at hA
  refine StarAlgebra.adjoin_induction (fun _ h ↦ ?_)
    (fun r ↦ by rw [AlgHomClass.commutes]; exact algebraMap_mem (extBondAlgebra Lx Ly) r)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun _ _ _ _ hx hy ↦ by rw [map_mul]; exact mul_mem hx hy)
    (fun _ _ hx ↦ by rw [map_star]; exact star_mem hx) hA
  rcases h with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [conjStarAlgAut_uTorusEM_extPlaquette hLy hLxLy q]; exact extX_mem_extBondAlgebra _
  · rw [conjStarAlgAut_uTorusEM_extX hLy hLxLy q]; exact extPlaquette_mem_extBondAlgebra _

/-- Extended bond-algebra automorphism on `extBondAlgebra Lx Ly` induced by `uTorus`. -/
noncomputable def uTorusBondEquiv (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    extBondAlgebra Lx Ly ≃⋆ₐ[ℂ] extBondAlgebra Lx Ly where
  toFun A := ⟨Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorus A.1,
    uTorus_mem_extBondAlgebra hLy hLxLy A.1 A.2⟩
  invFun A := ⟨Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorusEM A.1,
    uTorusEM_mem_extBondAlgebra hLy hLxLy A.1 A.2⟩
  left_inv A := Subtype.ext <| by simpa [uTorusEM_def] using conjStarAlgAut_star_conj uTorus A.1
  right_inv A := Subtype.ext <| by
    change Unitary.conjStarAlgAut ℂ _ uTorus (Unitary.conjStarAlgAut ℂ _ uTorusEM A.1) = A.1
    rw [uTorusEM_def, ← conjStarAlgAut_mul_apply, Unitary.mul_star_self, map_one]; rfl
  map_mul' A B := Subtype.ext (map_mul _ A.1 B.1)
  map_add' A B := Subtype.ext (map_add _ A.1 B.1)
  map_star' A := Subtype.ext (map_star _ A.1)
  map_smul' r A := Subtype.ext (map_smul _ r A.1)

/-- Inverse extended bond-algebra automorphism induced by `uTorusEM`. -/
noncomputable def uTorusEMBondEquiv (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    extBondAlgebra Lx Ly ≃⋆ₐ[ℂ] extBondAlgebra Lx Ly := (uTorusBondEquiv hLy hLxLy).symm

@[simp] lemma uTorusBondEquiv_apply (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (A : extBondAlgebra Lx Ly) :
    ((uTorusBondEquiv hLy hLxLy A : extBondAlgebra Lx Ly) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      = Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorus A := by rfl
@[simp] lemma uTorusEMBondEquiv_apply (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (A : extBondAlgebra Lx Ly) :
    ((uTorusEMBondEquiv hLy hLxLy A : extBondAlgebra Lx Ly) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      = Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorusEM A := by rfl
@[simp] lemma uTorusBondEquiv_symm_eq_uTorusEM (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    (uTorusBondEquiv (Lx := Lx) (Ly := Ly) hLy hLxLy).symm = uTorusEMBondEquiv hLy hLxLy := by rfl
@[simp] lemma uTorusBondEquiv_extPlaquette (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (q : TorusSite Lx Ly) :
    uTorusBondEquiv hLy hLxLy ⟨extPlaquette q, extPlaquette_mem_extBondAlgebra q⟩ =
      ⟨extX q, extX_mem_extBondAlgebra q⟩ :=
  Subtype.ext (conjStarAlgAut_uTorus_extPlaquette hLy hLxLy q)
@[simp] lemma uTorusBondEquiv_extX (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (q : TorusSite Lx Ly) :
    uTorusBondEquiv hLy hLxLy ⟨extX q, extX_mem_extBondAlgebra q⟩ =
      ⟨extPlaquette (q - (1, 1)), extPlaquette_mem_extBondAlgebra _⟩ :=
  Subtype.ext (conjStarAlgAut_uTorus_extX hLy hLxLy q)
@[simp] lemma uTorusEMBondEquiv_extX (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (q : TorusSite Lx Ly) :
    uTorusEMBondEquiv hLy hLxLy ⟨extX q, extX_mem_extBondAlgebra q⟩ =
      ⟨extPlaquette q, extPlaquette_mem_extBondAlgebra q⟩ :=
  Subtype.ext (conjStarAlgAut_uTorusEM_extX hLy hLxLy q)
@[simp] lemma uTorusEMBondEquiv_extPlaquette (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx)
    (q : TorusSite Lx Ly) :
    uTorusEMBondEquiv hLy hLxLy ⟨extPlaquette q, extPlaquette_mem_extBondAlgebra q⟩ =
      ⟨extX (q + (1, 1)), extX_mem_extBondAlgebra _⟩ :=
  Subtype.ext (conjStarAlgAut_uTorusEM_extPlaquette hLy hLxLy q)

end Finish2TorusAndFullDuality

end Papers.arxiv_2512_21436
