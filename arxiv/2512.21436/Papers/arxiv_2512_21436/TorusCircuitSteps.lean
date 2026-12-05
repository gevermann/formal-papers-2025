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

public import Papers.arxiv_2512_21436.TorusCircuitDefs

/-!
# Step-by-Step Conjugation Action of the Torus Duality Circuit

Proves the conjugation invariants of the initial fusion unitary `uStartTorus`
(`eqn:fusion_step_xm_torus`) and the sequential defect-movement unitaries `uMoveTorus` /
`uMoveSeq` (`eqn:u1_defect_motion_result`, `eqn:tear_terms`), working exclusively through the
canonical operators `extPlaquette`, `extBarePlaquette`, `extX`, `extZ`, `ancX`, and `ancZ`.
-/

public section

open QuantumInformation

namespace Papers.arxiv_2512_21436

section PlaquetteAndMoveCalculus

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

lemma pauliZProd_insert_notMem {m : ℕ} {i : Fin m} {s : Finset (Fin m)} (hi : i ∉ s) :
    pauliZProd (insert i s) = pauliZOp i * pauliZProd s := by
  have hs : symmDiff {i} s = insert i s := by
    ext k; by_cases hk : k = i <;> simp [Finset.mem_symmDiff, hk, hi]
  rw [← hs, ← pauliZProd_mul, pauliZProd_singleton]

lemma symmDiff_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (A B : Finset α) :
    symmDiff (A.image f) (B.image f) = (symmDiff A B).image f := by
  ext y; simp only [Finset.mem_symmDiff, Finset.mem_image]; refine ⟨?_, ?_⟩
  · rintro (⟨⟨a, ha, rfl⟩, hn⟩ | ⟨⟨b, hb, rfl⟩, hn⟩) <;>
      [exact ⟨a, Or.inl ⟨ha, fun h ↦ hn ⟨a, h, rfl⟩⟩, rfl⟩;
       exact ⟨b, Or.inr ⟨hb, fun h ↦ hn ⟨b, h, rfl⟩⟩, rfl⟩]
  · rintro ⟨a, h1 | h2, rfl⟩ <;>
      [exact Or.inl ⟨⟨a, h1.1, rfl⟩, fun ⟨_, hx, he⟩ ↦ h1.2 (hf he ▸ hx)⟩;
       exact Or.inr ⟨⟨a, h2.1, rfl⟩, fun ⟨_, hx, he⟩ ↦ h2.2 (hf he ▸ hx)⟩]

private lemma torusBoundarySites_eq_univ :
    (torusBoundarySites (Lx := Lx) (Ly := Ly) : Finset (BoundarySite Lx Ly)) = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr mem_torusBoundarySites

lemma eq_physIdx_or_ancIdx (k : ExtQubit Lx Ly) :
    (∃ q : TorusSite Lx Ly, physIdx q = k) ∨ ∃ s : BoundarySite Lx Ly, ancIdx s = k := by
  classical
  let U : Finset (ExtQubit Lx Ly) := Finset.univ.image physIdx ∪ torusBoundarySites.image ancIdx
  have hd : Disjoint (Finset.univ.image (physIdx (Lx := Lx) (Ly := Ly)))
      (torusBoundarySites.image ancIdx) := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨q, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨s, _, hs⟩; exact physIdx_ne_ancIdx q s hs.symm
  have hcard : U.card = Fintype.card (ExtQubit Lx Ly) := by
    rw [Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (physIdx_injective Lx Ly),
      Finset.card_image_of_injective _ (ancIdx_injective Lx Ly), Finset.card_univ,
      Fintype.card_prod, ZMod.card, ZMod.card, torusBoundarySites_eq_univ,
      Finset.card_univ, card_boundarySite, Fintype.card_fin]
  rcases Finset.mem_union.mp ((Finset.eq_univ_of_card U hcard).symm ▸ Finset.mem_univ k) with
      h | h <;> rcases Finset.mem_image.mp h with ⟨x, _, rfl⟩ <;>
    [exact Or.inl ⟨x, rfl⟩; exact Or.inr ⟨x, rfl⟩]

private lemma zmod_one_ne_zero' {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  simpa using zmod_natCast_ne_zero (n := n) (k := 1) le_rfl (by omega)

/-- Bare plaquette operator `extBarePlaquette q` as a multi-qubit Pauli-$Z$ word. -/
theorem extBarePlaquette_eq_pauliZProd (q : TorusSite Lx Ly) :
    extBarePlaquette q = pauliZProd ((plaquetteCorners q).image physIdx) := by
  rw [extBarePlaquette_def, extBarePlaqSupport_def]

lemma extBarePlaquette_eq_mul (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (q : TorusSite Lx Ly) :
    extBarePlaquette q =
      extZ q * extZ (q + (1, 0)) * extZ (q + (0, 1)) * extZ (q + (1, 1)) := by
  rw [← physLift_barePlaquette, barePlaquette_eq_mul hLx hLy, map_mul, map_mul, map_mul,
    physLift_physZ, physLift_physZ, physLift_physZ, physLift_physZ]

lemma extPlaquette_of_mem {q : TorusSite Lx Ly} (hq : q.1 = 0 ∨ q.2 = 0) :
    extPlaquette q = extBarePlaquette q * ancZ ⟨q, hq⟩ := by
  rw [extPlaquette_eq_mul_ancZOpt, ancZOpt_of_mem hq]

lemma extPlaquette_of_notMem {q : TorusSite Lx Ly} (hq : ¬ (q.1 = 0 ∨ q.2 = 0)) :
    extPlaquette q = extBarePlaquette q := by
  rw [extPlaquette_eq_mul_ancZOpt, ancZOpt_of_notMem hq, mul_one]

lemma extPlaquette_eq_pauliZProd (q : TorusSite Lx Ly) :
    extPlaquette q = pauliZProd (if h : q.1 = 0 ∨ q.2 = 0 then
      insert (ancIdx ⟨q, h⟩) ((plaquetteCorners q).image physIdx)
    else (plaquetteCorners q).image physIdx) := by
  rw [extPlaquette_def, extPlaqSupport_def, extBarePlaqSupport_def]

lemma torusMoveCzEdges_ne (m : ℕ) :
    ∀ e ∈ (torusMoveCzEdges (Lx := Lx) (Ly := Ly) m), e.1 ≠ e.2 := by
  intro e he
  rw [torusMoveCzEdges_def] at he
  rcases Finset.mem_image.mp he with ⟨⟨q, d⟩, hqd, rfl⟩
  rw [Finset.mem_filter] at hqd
  exact fun h ↦ hqd.2 (physIdx_inj.mp h ▸ (Finset.mem_sdiff.mp (Finset.mem_product.mp hqd.1).1).1)

lemma injOn_moveH (m : ℕ) :
    Set.InjOn (fun k : ℕ ↦ physIdx (((k : ℕ) : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly)))
      (Set.Icc (m + 2 - 1) Lx) := fun _ ha _ hb heq ↦
  zmod_natCast_injOn_Icc (by omega) le_rfl ha hb (Prod.ext_iff.mp (physIdx_inj.mp heq)).1

lemma injOn_moveV (m : ℕ) :
    Set.InjOn (fun k : ℕ ↦ physIdx (((m + 1 : ℕ) : ZMod Lx), (k : ZMod Ly)))
      (Set.Icc (m + 2 - 1) Ly) := fun _ ha _ hb heq ↦
  zmod_natCast_injOn_Icc (by omega) le_rfl ha hb (Prod.ext_iff.mp (physIdx_inj.mp heq)).2

/-- Single-step conjugation under `uMoveTorus m` for sign-free Pauli words. -/
theorem conjStarAlgAut_uMoveTorus_pauliWord {m : ℕ} (_hLxLy : Ly ≤ Lx) (_hm : m < Ly - 1)
    (sx sz : Finset (ExtQubit Lx Ly))
    (hH : ((torusLayer (m + 1)).image physIdx) ∩ moveCxX m sx ∩ moveCxZ m sz = ∅)
    (hCz : (torusMoveCzEdges m).filter
      (fun e ↦ e.1 ∈ moveOutX m sx sz ∧ e.2 ∈ moveOutX m sx sz) = ∅)
    (hU0₁ : ¬ (physIdx (((m + 1 : ℕ) : ZMod Lx), 0) ∈ moveOutX m sx sz ∧
      physIdx (((m + 2 : ℕ) : ZMod Lx), 0) ∈ moveOutX m sx sz))
    (hU0₂ : ¬ (physIdx (0, ((m + 1 : ℕ) : ZMod Ly)) ∈ moveOutX m sx sz ∧
      physIdx (0, ((m + 2 : ℕ) : ZMod Ly)) ∈ moveOutX m sx sz)) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      (uMoveTorus m) (pauliXProd sx * pauliZProd sz) =
      pauliXProd (moveOutX m sx sz) * pauliZProd (moveOutZ m sx sz) := by
  have hne1 : physIdx (((m + 1 : ℕ) : ZMod Lx), (0 : ZMod Ly)) ≠
      physIdx (((m + 2 : ℕ) : ZMod Lx), 0) := fun h ↦ by
    have := zmod_natCast_injOn_Icc (n := Lx) (a := m + 2) (b := m + 2) (by omega) (by omega)
      ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩ (Prod.ext_iff.mp (physIdx_inj.mp h)).1; omega
  have hne2 : physIdx ((0 : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly)) ≠
      physIdx (0, ((m + 2 : ℕ) : ZMod Ly)) := fun h ↦ by
    have := zmod_natCast_injOn_Icc (n := Ly) (a := m + 2) (b := m + 2) (by omega) (by omega)
      ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩ (Prod.ext_iff.mp (physIdx_inj.mp h)).2; omega
  let A := extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly
  let conj := Unitary.conjStarAlgAut ℂ A
  have h1 : conj (cxHorizontalLayerTorus m) (pauliXProd sx * pauliZProd sz) =
      pauliXProd (cxStaircaseXSet (m + 2) Lx
          (fun k : ℕ ↦ physIdx ((k : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly))) sx) *
        pauliZProd (cxStaircaseZSet (m + 2) Lx
          (fun k : ℕ ↦ physIdx ((k : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly))) sz) := by
    rw [cxHorizontalLayerTorus_def]
    exact conjStarAlgAut_cxStaircase (n := Lx * Ly + (Lx + Ly - 1))
      (a := m + 2) (b := Lx) (by omega)
      (fun k : ℕ ↦ physIdx (((k : ℕ) : ZMod Lx), ((m + 1 : ℕ) : ZMod Ly))) (injOn_moveH m) sx sz
  have h2 : conj (cxVerticalLayerTorus m)
        (conj (cxHorizontalLayerTorus m) (pauliXProd sx * pauliZProd sz)) =
      pauliXProd (moveCxX m sx) * pauliZProd (moveCxZ m sz) := by
    rw [h1, cxVerticalLayerTorus_def, moveCxX_def, moveCxZ_def]
    exact conjStarAlgAut_cxStaircase (n := Lx * Ly + (Lx + Ly - 1))
      (a := m + 2) (b := Ly) (by omega)
      (fun k : ℕ ↦ physIdx (((m + 1 : ℕ) : ZMod Lx), (k : ZMod Ly))) (injOn_moveV m) _ _
  have h3 : conj (hadamardLayerTorus (m + 1))
        (pauliXProd (moveCxX m sx) * pauliZProd (moveCxZ m sz)) =
      pauliXProd (moveOutX m sx sz) * pauliZProd (moveHZ m sx sz) := by
    rw [hadamardLayerTorus_def,
      conjStarAlgAut_hadamardProd ((torusLayer (m + 1)).image physIdx)
        (moveCxX m sx) (moveCxZ m sz),
      hH, Finset.card_empty, pow_zero, one_smul, ← moveOutX_def, ← moveHZ_def]
  have h4 : conj (czInterLayerTorus m)
        (pauliXProd (moveOutX m sx sz) * pauliZProd (moveHZ m sx sz)) =
      pauliXProd (moveOutX m sx sz) *
        pauliZProd (symmDiff (moveHZ m sx sz) (symmDiffFold (torusMoveCzEdges m) (fun e ↦
          symmDiff (if e.1 ∈ moveOutX m sx sz then {e.2} else ∅)
            (if e.2 ∈ moveOutX m sx sz then {e.1} else ∅)))) := by
    rw [czInterLayerTorus_def,
      conjStarAlgAut_czProd (torusMoveCzEdges m) (torusMoveCzEdges_ne m)
        (moveOutX m sx sz) (moveHZ m sx sz),
      hCz, Finset.card_empty, pow_zero, one_smul]
  have h5 : conj (u0MoveTorus m)
        (pauliXProd (moveOutX m sx sz) *
          pauliZProd (symmDiff (moveHZ m sx sz) (symmDiffFold (torusMoveCzEdges m) (fun e ↦
            symmDiff (if e.1 ∈ moveOutX m sx sz then {e.2} else ∅)
              (if e.2 ∈ moveOutX m sx sz then {e.1} else ∅))))) =
      pauliXProd (moveOutX m sx sz) * pauliZProd (moveOutZ m sx sz) := by
    rw [u0MoveTorus_def, conjStarAlgAut_mul_apply,
      conjStarAlgAut_czUnitary_pauliWord hne2 (moveOutX m sx sz) _,
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' hU0₂), one_smul,
      conjStarAlgAut_czUnitary_pauliWord hne1 (moveOutX m sx sz) _,
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' hU0₁), one_smul]
    congr 2; exact (moveOutZ_def m sx sz).symm
  rw [uMoveTorus_def]
  change conj (u0MoveTorus m * czInterLayerTorus m * hadamardLayerTorus (m + 1) *
    cxVerticalLayerTorus m * cxHorizontalLayerTorus m) (pauliXProd sx * pauliZProd sz) = _
  simp only [conj, conjStarAlgAut_mul_apply]
  rw [h2, h3, h4, h5]

lemma physIdx_notMem_of_disjoint {P L : Finset (TorusSite Lx Ly)}
    {A : Finset (BoundarySite Lx Ly)} (hdisj : Disjoint P L) {q : TorusSite Lx Ly} (hq : q ∈ L) :
    physIdx q ∉ (P.image physIdx ∪ A.image ancIdx) := by
  simp only [Finset.mem_union, Finset.mem_image, physIdx_inj, not_or]
  exact ⟨fun ⟨p, hp, he⟩ ↦ Finset.disjoint_left.mp hdisj hp (he ▸ hq),
    fun ⟨s, _, hs⟩ ↦ ancIdx_ne_physIdx s q hs⟩

lemma conjStarAlgAut_uMoveTorus_of_disjoint {m : ℕ} (hLxLy : Ly ≤ Lx) (hm : m < Ly - 1)
    {sxP szP : Finset (TorusSite Lx Ly)} (hxP : Disjoint sxP (torusLayer (m + 1)))
    (hzP : Disjoint szP (torusLayer (m + 1))) (sxA szA : Finset (BoundarySite Lx Ly))
    (hCz : (torusMoveCzEdges m).filter (fun e ↦
        e.1 ∈ (sxP.image physIdx ∪ sxA.image ancIdx) ∧
        e.2 ∈ (sxP.image physIdx ∪ sxA.image ancIdx)) = ∅)
    (hU0₁ : ¬ (physIdx (((m + 1 : ℕ) : ZMod Lx), 0) ∈ (sxP.image physIdx ∪ sxA.image ancIdx) ∧
        physIdx (((m + 2 : ℕ) : ZMod Lx), 0) ∈ (sxP.image physIdx ∪ sxA.image ancIdx)))
    (hU0₂ : ¬ (physIdx (0, ((m + 1 : ℕ) : ZMod Ly)) ∈ (sxP.image physIdx ∪ sxA.image ancIdx) ∧
        physIdx (0, ((m + 2 : ℕ) : ZMod Ly)) ∈ (sxP.image physIdx ∪ sxA.image ancIdx))) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (uMoveTorus m)
      (pauliXProd (sxP.image physIdx ∪ sxA.image ancIdx) *
        pauliZProd (szP.image physIdx ∪ szA.image ancIdx)) =
      pauliXProd (sxP.image physIdx ∪ sxA.image ancIdx) * pauliZProd (symmDiff
        (symmDiff (symmDiff (symmDiff (szP.image physIdx ∪ szA.image ancIdx)
          (symmDiffFold (torusMoveCzEdges m) (fun e ↦
            symmDiff (if e.1 ∈ (sxP.image physIdx ∪ sxA.image ancIdx) then {e.2} else ∅)
              (if e.2 ∈ (sxP.image physIdx ∪ sxA.image ancIdx) then {e.1} else ∅))))
          (if physIdx (0, ((m + 1 : ℕ) : ZMod Ly)) ∈
              (sxP.image physIdx ∪ sxA.image ancIdx) then
            {physIdx (0, ((m + 2 : ℕ) : ZMod Ly))} else ∅))
          (if physIdx (0, ((m + 2 : ℕ) : ZMod Ly)) ∈
              (sxP.image physIdx ∪ sxA.image ancIdx) then
            {physIdx (0, ((m + 1 : ℕ) : ZMod Ly))} else ∅))
        (symmDiff (if physIdx (((m + 1 : ℕ) : ZMod Lx), 0) ∈
              (sxP.image physIdx ∪ sxA.image ancIdx) then
            {physIdx (((m + 2 : ℕ) : ZMod Lx), 0)} else ∅)
          (if physIdx (((m + 2 : ℕ) : ZMod Lx), 0) ∈
              (sxP.image physIdx ∪ sxA.image ancIdx) then
            {physIdx (((m + 1 : ℕ) : ZMod Lx), 0)} else ∅))) := by
  classical
  let sx := sxP.image (physIdx (Lx := Lx) (Ly := Ly)) ∪ sxA.image ancIdx
  let sz := szP.image (physIdx (Lx := Lx) (Ly := Ly)) ∪ szA.image ancIdx
  have hsx : sx = sxP.image physIdx ∪ sxA.image ancIdx := rfl
  have hcxX : moveCxX m sx = sx := by
    rw [moveCxX_def, cxStaircaseXSet_of_disjoint _ (fun j hj ↦ physIdx_notMem_of_disjoint hxP
        (moveLayerH_mem_torusLayer hm (by have := (Set.mem_Icc.mp hj).1; omega)
          (Set.mem_Icc.mp hj).2)),
      cxStaircaseXSet_of_disjoint _ (fun j hj ↦ physIdx_notMem_of_disjoint hxP
        (moveLayerV_mem_torusLayer hLxLy hm (by have := (Set.mem_Icc.mp hj).1; omega)
          (Set.mem_Icc.mp hj).2))]
  have hcxZ : moveCxZ m sz = sz := by
    rw [moveCxZ_def, cxStaircaseZSet_of_disjoint (by omega) _ (injOn_moveH m) (fun j hj ↦
        physIdx_notMem_of_disjoint hzP (moveLayerH_mem_torusLayer hm
          (by have := (Set.mem_Icc.mp hj).1; omega) (Set.mem_Icc.mp hj).2)),
      cxStaircaseZSet_of_disjoint (by omega) _ (injOn_moveV m) (fun j hj ↦
        physIdx_notMem_of_disjoint hzP (moveLayerV_mem_torusLayer hLxLy hm
          (by have := (Set.mem_Icc.mp hj).1; omega) (Set.mem_Icc.mp hj).2))]
  have hLdisj : ∀ (S : Finset (TorusSite Lx Ly)), Disjoint S (torusLayer (m + 1)) →
      ∀ (A : Finset (BoundarySite Lx Ly)),
      ((torusLayer (m + 1)).image physIdx) ∩ (S.image physIdx ∪ A.image ancIdx) = ∅ :=
    fun S hS A ↦ Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hk).1 with ⟨q, hqL, rfl⟩
      exact physIdx_notMem_of_disjoint hS hqL (Finset.mem_inter.mp hk).2
  have hInterEmpty : ((torusLayer (m + 1)).image physIdx) ∩ symmDiff sx sz = ∅ := by
    ext k
    simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.notMem_empty, iff_false, not_and]
    rintro hkL (⟨hkx, _⟩ | ⟨hkz, _⟩)
    · exact absurd (Finset.mem_inter.mpr ⟨hkL, hkx⟩)
        (Finset.eq_empty_iff_forall_notMem.mp (hLdisj sxP hxP sxA) k)
    · exact absurd (Finset.mem_inter.mpr ⟨hkL, hkz⟩)
        (Finset.eq_empty_iff_forall_notMem.mp (hLdisj szP hzP szA) k)
  have hmoX : moveOutX m sx sz = sx := by
    rw [moveOutX_def, hcxX, hcxZ, hInterEmpty, ← Finset.bot_eq_empty, symmDiff_bot]
  have hmHZ : moveHZ m sx sz = sz := by
    rw [moveHZ_def, hcxX, hcxZ, hInterEmpty, ← Finset.bot_eq_empty, symmDiff_bot]
  have hH : ((torusLayer (m + 1)).image physIdx) ∩ moveCxX m sx ∩ moveCxZ m sz = ∅ := by
    rw [hcxX, hLdisj sxP hxP sxA, Finset.empty_inter]
  have hres := conjStarAlgAut_uMoveTorus_pauliWord hLxLy hm sx sz hH
    (by rw [hmoX, hsx]; exact hCz) (fun h ↦ hU0₁ (by rw [← hsx, ← hmoX]; exact h))
    (fun h ↦ hU0₂ (by rw [← hsx, ← hmoX]; exact h))
  rw [hmoX, moveOutZ_def, hmoX, hmHZ] at hres
  dsimp only [sx, sz] at hres
  rw [hres]
  congr 2
  simp only [symmDiff_assoc]

lemma conjStarAlgAut_uMoveTorus_of_disjoint_Z {m : ℕ} (hLxLy : Ly ≤ Lx) (hm : m < Ly - 1)
    {szP : Finset (TorusSite Lx Ly)} (hzP : Disjoint szP (torusLayer (m + 1)))
    (sxA szA : Finset (BoundarySite Lx Ly)) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (uMoveTorus m)
      (pauliXProd (sxA.image ancIdx) * pauliZProd (szP.image physIdx ∪ szA.image ancIdx)) =
      pauliXProd (sxA.image ancIdx) * pauliZProd (szP.image physIdx ∪ szA.image ancIdx) := by
  classical
  have hAnc : ∀ q : TorusSite Lx Ly, physIdx q ∉ sxA.image ancIdx := fun q h ↦ by
    rcases Finset.mem_image.mp h with ⟨s, _, hs⟩; exact ancIdx_ne_physIdx s q hs
  have hCz : (torusMoveCzEdges m).filter (fun e ↦
      e.1 ∈ ((∅ : Finset _).image physIdx ∪ sxA.image ancIdx) ∧
      e.2 ∈ ((∅ : Finset _).image physIdx ∪ sxA.image ancIdx)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun e he hm' ↦ by
      rw [torusMoveCzEdges_def] at he
      rcases Finset.mem_image.mp he with ⟨⟨p, d⟩, _, rfl⟩
      simp only [Finset.image_empty, Finset.empty_union] at hm'; exact hAnc p hm'.1
  have h := conjStarAlgAut_uMoveTorus_of_disjoint hLxLy hm (Finset.disjoint_empty_left _) hzP
    sxA szA hCz (by simp [hAnc]) (by simp [hAnc])
  simp only [Finset.image_empty, Finset.empty_union] at h
  rw [symmDiffFold_eq_empty _ _ fun e he ↦ by
    rw [torusMoveCzEdges_def] at he
    rcases Finset.mem_image.mp he with ⟨⟨p, d⟩, _, rfl⟩; simp [hAnc p, hAnc (p + d)],
    ← Finset.bot_eq_empty, symmDiff_bot] at h
  simpa only [hAnc, ↓reduceIte, ← Finset.bot_eq_empty, symmDiff_bot] using h

lemma conjStarAlgAut_uMoveTorus_of_subset {m : ℕ} (hLxLy : Ly ≤ Lx) (hm : m < Ly - 1)
    {sxP szP : Finset (TorusSite Lx Ly)} (hxP : sxP ⊆ torusU m) (hzP : szP ⊆ torusU m)
    (sxA szA : Finset (BoundarySite Lx Ly)) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (uMoveTorus m)
      (pauliXProd (sxP.image physIdx ∪ sxA.image ancIdx) *
        pauliZProd (szP.image physIdx ∪ szA.image ancIdx)) =
      pauliXProd (sxP.image physIdx ∪ sxA.image ancIdx) *
        pauliZProd (szP.image physIdx ∪ szA.image ancIdx) := by
  classical
  have hd := disjoint_torusU_torusLayer (Lx := Lx) (Ly := Ly) hLxLy hm
  have hdx : Disjoint sxP (torusLayer (m + 1)) := Finset.disjoint_of_subset_left hxP hd
  have hdz : Disjoint szP (torusLayer (m + 1)) := Finset.disjoint_of_subset_left hzP hd
  have hnotU : ∀ q, q ∉ torusU m → physIdx q ∉ (sxP.image physIdx ∪ sxA.image ancIdx) :=
    fun q hq ↦ by
      simp only [Finset.mem_union, Finset.mem_image, physIdx_inj, not_or]
      exact ⟨fun ⟨p, hp, he⟩ ↦ hq (he ▸ hxP hp), fun ⟨s, _, hs⟩ ↦ ancIdx_ne_physIdx s q hs⟩
  have hczNotMem : ∀ e ∈ (torusMoveCzEdges m : Finset (ExtQubit Lx Ly × ExtQubit Lx Ly)),
      e.1 ∉ (sxP.image physIdx ∪ sxA.image ancIdx) ∧
      e.2 ∉ (sxP.image physIdx ∪ sxA.image ancIdx) := fun e he ↦ by
    rw [torusMoveCzEdges_def] at he
    rcases Finset.mem_image.mp he with ⟨⟨p, d⟩, hpd, rfl⟩
    have hpd1 := Finset.mem_product.mp (Finset.mem_filter.mp hpd).1
    have hps := Finset.mem_sdiff.mp hpd1.1
    refine ⟨physIdx_notMem_of_disjoint hdx hps.1, hnotU (p + d) ?_⟩
    have hLayer := hps.1
    rw [torusLayer_lt (by omega : m + 1 < Ly), Finset.mem_union, Finset.mem_filter] at hLayer
    have hpb := hLayer.resolve_right hps.2
    have hpd' : d = (1, 0) ∨ d = (0, 1) ∨ d = (1, 1) := by
      simpa [torusMoveDirs_def] using hpd1.2
    have hpx : (p + d).1 = 0 ∨ m + 1 ≤ (p + d).1.val := by
      rcases hpd' with rfl | rfl | rfl <;> simp only [Prod.fst_add, add_zero]
      · exact zmod_add_one_zero_or_val_ge (by omega) hpb.2.1
      · exact Or.inr hpb.2.1
      · exact zmod_add_one_zero_or_val_ge (by omega) hpb.2.1
    have hpy : (p + d).2 = 0 ∨ m + 1 ≤ (p + d).2.val := by
      rcases hpd' with rfl | rfl | rfl <;> simp only [Prod.snd_add, add_zero]
      · exact Or.inr hpb.2.2.1
      · exact zmod_add_one_zero_or_val_ge (by omega) hpb.2.2.1
      · exact zmod_add_one_zero_or_val_ge (by omega) hpb.2.2.1
    rw [mem_torusU_iff hLxLy (by omega)]
    rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · rcases hpy with hy0 | hyle
      · exact absurd (hy0 ▸ ZMod.val_zero : (p + d).2.val = 0) (by omega)
      · omega
    · rcases hpx with hx0 | hxle
      · exact absurd (hx0 ▸ ZMod.val_zero : (p + d).1.val = 0) (by omega)
      · omega
    · rcases hpx with hx0 | hxle
      · exact h1 hx0
      · rcases hpy with hy0 | hyle
        · exact h2 hy0
        · omega
  have hCz : (torusMoveCzEdges m).filter (fun e ↦
      e.1 ∈ (sxP.image physIdx ∪ sxA.image ancIdx) ∧
      e.2 ∈ (sxP.image physIdx ∪ sxA.image ancIdx)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun e he hm' ↦ (hczNotMem e he).1 hm'.1
  have hU0₁ := hnotU _ (notMem_torusU_x0 (m + 1) hLxLy (by omega) le_rfl (by omega))
  have hU0₂ := hnotU _ (notMem_torusU_x0 (m + 2) hLxLy (by omega) (by omega) (by omega))
  have hU0₃ := hnotU _ (notMem_torusU_0y (m + 1) hLxLy (by omega) le_rfl (by omega))
  have hU0₄ := hnotU _ (notMem_torusU_0y (m + 2) hLxLy (by omega) (by omega) (by omega))
  have h := conjStarAlgAut_uMoveTorus_of_disjoint hLxLy hm hdx hdz sxA szA hCz
    (fun hm' ↦ hU0₁ hm'.1) (fun hm' ↦ hU0₃ hm'.1)
  rw [symmDiffFold_eq_empty _ _ fun e he ↦ by simp [(hczNotMem e he).1, (hczNotMem e he).2],
    ← Finset.bot_eq_empty, symmDiff_bot] at h
  simpa only [hU0₁, hU0₂, hU0₃, hU0₄, ↓reduceIte, ← Finset.bot_eq_empty, symmDiff_bot] using h

lemma torusU_mono {a b : ℕ} (hab : a ≤ b) :
    (torusU (Lx := Lx) (Ly := Ly) a) ⊆ torusU b := by
  induction hab with
  | refl => exact Finset.Subset.rfl
  | step _ ih => rw [torusU_succ]; exact ih.trans Finset.subset_union_left

end PlaquetteAndMoveCalculus

section StartTorusAction

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

omit [NeZero Lx] [NeZero Ly] in
private lemma flipCzPhysNb_symmDiff_plaquetteCorners (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (s : BoundarySite Lx Ly) :
    symmDiff (flipCzPhysNb s) (plaquetteCorners s.1) = startCzPhysNb s := by
  have hx1 := zmod_one_ne_zero' (n := Lx) (by omega)
  have hy1 := zmod_one_ne_zero' (n := Ly) (by omega)
  rcases s with ⟨⟨sx, sy⟩, hs⟩; ext ⟨px, py⟩
  simp only [Finset.mem_symmDiff, mem_plaquetteCorners]; by_cases hs0 : (sx, sy) = (0, 0)
  · rcases Prod.ext_iff.mp hs0 with ⟨rfl, rfl⟩; by_cases hp : (px, py) = (0, 0) <;>
      simp [flipCzPhysNb_def, startCzPhysNb_def, hp, Prod.ext_iff, hx1.symm, hy1.symm]
  · by_cases hy0 : sy = 0
    · subst hy0; by_cases hpy : py = 0 <;> by_cases hx : px = sx <;>
        simp [flipCzPhysNb_def, startCzPhysNb_def, hs0, Prod.ext_iff, hpy, hx, hy1.symm]
    · have hx0 : sx = 0 := hs.resolve_right hy0; subst hx0
      by_cases hpx : px = 0 <;> by_cases hy : py = sy <;>
        simp [flipCzPhysNb_def, startCzPhysNb_def, hs0, hy0, Prod.ext_iff, hpx, hy, hx1.symm]

private lemma mem_torusStartCzEdges_iff (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (e : ExtQubit Lx Ly × ExtQubit Lx Ly) :
    e ∈ (torusStartCzEdges (Lx := Lx) (Ly := Ly)) ↔
      ∃ s : BoundarySite Lx Ly, ∃ p ∈ startCzPhysNb s, e = (ancIdx s, physIdx p) := by
  have hS : ∀ x : ExtQubit Lx Ly × ExtQubit Lx Ly, x ∈ (torusSPrimeCzEdges : Finset _) ↔
      ∃ s : BoundarySite Lx Ly, ∃ p ∈ plaquetteCorners s.1, x = (ancIdx s, physIdx p) := by
    rintro ⟨u, v⟩
    simp only [torusSPrimeCzEdges_def, Finset.mem_image,
      mem_plaquetteCorners, Prod.mk.injEq]; constructor
    · rintro ⟨⟨s, d⟩, hd, rfl, rfl⟩
      rcases (by simpa [torusPlaqOffsets_def] using hd :
          d = (0, 0) ∨ d = (1, 0) ∨ d = (0, 1) ∨ d = (1, 1)) with rfl | rfl | rfl | rfl <;>
        [exact ⟨s, s.1, Or.inl rfl, rfl, by simp⟩; exact ⟨s, _, Or.inr (Or.inl rfl), rfl, rfl⟩;
         exact ⟨s, _, Or.inr (Or.inr (Or.inl rfl)), rfl, rfl⟩;
         exact ⟨s, _, Or.inr (Or.inr (Or.inr rfl)), rfl, rfl⟩]
    · rintro ⟨s, p, hp, rfl, rfl⟩
      rcases hp with rfl | rfl | rfl | rfl <;>
        [exact ⟨(s, (0, 0)), by simp [torusPlaqOffsets_def], rfl, by simp⟩;
         exact ⟨(s, (1, 0)), by simp [torusPlaqOffsets_def], rfl, rfl⟩;
         exact ⟨(s, (0, 1)), by simp [torusPlaqOffsets_def], rfl, rfl⟩;
         exact ⟨(s, (1, 1)), by simp [torusPlaqOffsets_def], rfl, rfl⟩]
  have hF : ∀ x : ExtQubit Lx Ly × ExtQubit Lx Ly, x ∈ (torusFlipCzEdges : Finset _) ↔
      ∃ s : BoundarySite Lx Ly, ∃ p ∈ flipCzPhysNb s, x = (ancIdx s, physIdx p) := fun x ↦ by
    simp only [torusFlipCzEdges_def, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_Ico, Finset.mem_singleton]; constructor
    · rintro (rfl | ⟨k, hk, h⟩ | ⟨k, hk, h⟩)
      · exact ⟨⟨(0, 0), Or.inl rfl⟩, (0, 0), by simp [flipCzPhysNb_def], rfl⟩
      · have hne : ((k : ZMod Lx), (0 : ZMod Ly)) ≠ (0, 0) :=
          fun h0 ↦ zmod_natCast_ne_zero hk.1 hk.2 (congr_arg Prod.fst h0)
        rcases h with rfl | rfl <;> exact ⟨⟨((k : ZMod Lx), 0), Or.inr rfl⟩, _,
          by simp [flipCzPhysNb_def, hne, Prod.ext_iff], rfl⟩
      · have hy := zmod_natCast_ne_zero (n := Ly) hk.1 hk.2
        have hne : ((0 : ZMod Lx), (k : ZMod Ly)) ≠ (0, 0) := fun h0 ↦ hy (congr_arg Prod.snd h0)
        rcases h with rfl | rfl <;> exact ⟨⟨(0, (k : ZMod Ly)), Or.inl rfl⟩, _,
          by simp [flipCzPhysNb_def, hne, hy, Prod.ext_iff], rfl⟩
    · rintro ⟨s, p, hp, rfl⟩; by_cases hs0 : s.1 = (0, 0)
      · simp only [flipCzPhysNb_def, hs0, ↓reduceIte, Finset.mem_singleton] at hp; subst hp
        exact Or.inl (Prod.ext (congrArg ancIdx (Subtype.ext hs0)) rfl)
      · by_cases hy0 : s.1.2 = 0
        · have hx0 : s.1.1 ≠ 0 := fun h ↦ hs0 (Prod.ext h hy0)
          simp only [flipCzPhysNb_def, hs0, hy0, ↓reduceIte, Finset.mem_insert,
            Finset.mem_singleton] at hp
          refine Or.inr (Or.inl ⟨s.1.1.val, zmod_val_mem_Ico hx0, ?_⟩)
          rcases hp with rfl | rfl <;> [left; right] <;> simp [Subtype.ext_iff, hy0, Prod.ext_iff]
        · have hx0 : s.1.1 = 0 := s.2.resolve_right hy0
          simp only [flipCzPhysNb_def, hs0, hy0, ↓reduceIte, Finset.mem_insert,
            Finset.mem_singleton] at hp
          refine Or.inr (Or.inr ⟨s.1.2.val, zmod_val_mem_Ico hy0, ?_⟩)
          rcases hp with rfl | rfl <;> [left; right] <;> simp [Subtype.ext_iff, hx0, Prod.ext_iff]
  rw [torusStartCzEdges_def, Finset.mem_symmDiff, hF, hS]; constructor
  · rintro (⟨⟨s, p, hp, rfl⟩, hn⟩ | ⟨⟨s, p, hp, rfl⟩, hn⟩)
    · exact ⟨s, p, flipCzPhysNb_symmDiff_plaquetteCorners hLx hLy s ▸ Finset.mem_symmDiff.mpr
        (Or.inl ⟨hp, fun h ↦ hn ⟨s, p, h, rfl⟩⟩), rfl⟩
    · exact ⟨s, p, flipCzPhysNb_symmDiff_plaquetteCorners hLx hLy s ▸ Finset.mem_symmDiff.mpr
        (Or.inr ⟨hp, fun h ↦ hn ⟨s, p, h, rfl⟩⟩), rfl⟩
  · rintro ⟨s, p, hp, rfl⟩
    rw [← flipCzPhysNb_symmDiff_plaquetteCorners hLx hLy s, Finset.mem_symmDiff] at hp
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;>
      exact ⟨⟨s, p, h1, rfl⟩, fun ⟨_, _, hp', he⟩ ↦ h2 (ancIdx_inj.mp (Prod.ext_iff.mp he).1 ▸
        physIdx_inj.mp (Prod.ext_iff.mp he).2 ▸ hp')⟩

private lemma mem_startCzAncNb_iff (q : TorusSite Lx Ly) (s : BoundarySite Lx Ly) :
    s ∈ startCzAncNb q ↔ q ∈ startCzPhysNb s := by
  rw [startCzAncNb_def, Finset.mem_filter, and_iff_right (mem_torusBoundarySites s)]

lemma conjStarAlgAut_uStartTorus_pauliWord (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (sxP szP : Finset (TorusSite Lx Ly)) (szA : Finset (BoundarySite Lx Ly))
    (hdisj : sxP = ∅ ∨ szA = ∅) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uStartTorus
      (pauliXProd (sxP.image physIdx) * pauliZProd (szP.image physIdx ∪ szA.image ancIdx)) =
      pauliXProd (sxP.image physIdx ∪ szA.image ancIdx) *
        pauliZProd (symmDiff (szP.image physIdx)
          ((symmDiffFold szA startCzPhysNb).image physIdx ∪
            (symmDiffFold sxP startCzAncNb).image ancIdx)) := by
  classical
  let sx := sxP.image (physIdx (Lx := Lx) (Ly := Ly)) ∪ szA.image ancIdx
  have hma : ∀ s, ancIdx s ∈ sx ↔ s ∈ szA := fun s ↦ by
    simp [sx, Finset.mem_union, Finset.mem_image, ancIdx_inj, physIdx_ne_ancIdx]
  have hmp : ∀ p, physIdx p ∈ sx ↔ p ∈ sxP := fun p ↦ by
    simp [sx, Finset.mem_union, Finset.mem_image, physIdx_inj, ancIdx_ne_physIdx]
  have hH : torusBoundarySites.image (ancIdx (Lx := Lx) (Ly := Ly)) ∩
      sxP.image physIdx ∩ (szP.image physIdx ∪ szA.image ancIdx) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
      have hk1 := Finset.mem_inter.mp (Finset.mem_inter.mp hk).1
      rcases Finset.mem_image.mp hk1.1 with ⟨s, _, rfl⟩
      rcases Finset.mem_image.mp hk1.2 with ⟨p, _, hp⟩; exact physIdx_ne_ancIdx p s hp
  have hxH : symmDiff (sxP.image physIdx) (torusBoundarySites.image ancIdx ∩
        symmDiff (sxP.image physIdx) (szP.image physIdx ∪ szA.image ancIdx)) = sx := by
    ext k; rcases eq_physIdx_or_ancIdx (Lx := Lx) (Ly := Ly) k with ⟨q, rfl⟩ | ⟨s, rfl⟩ <;>
      simp [sx, Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_image, Finset.mem_union,
        physIdx_ne_ancIdx, ancIdx_ne_physIdx]
  have hzH : symmDiff (szP.image physIdx ∪ szA.image ancIdx) (torusBoundarySites.image ancIdx ∩
        symmDiff (sxP.image physIdx) (szP.image physIdx ∪ szA.image ancIdx)) =
      szP.image physIdx := by
    ext k; rcases eq_physIdx_or_ancIdx (Lx := Lx) (Ly := Ly) k with ⟨q, rfl⟩ | ⟨s, rfl⟩ <;>
      simp [Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_image, Finset.mem_union,
        physIdx_ne_ancIdx, ancIdx_ne_physIdx]
  have hemem := mem_torusStartCzEdges_iff (Lx := Lx) (Ly := Ly) hLx hLy
  have hne : ∀ e ∈ (torusStartCzEdges (Lx := Lx) (Ly := Ly)), e.1 ≠ e.2 := fun e he ↦ by
    rcases (hemem e).mp he with ⟨s, p, _, rfl⟩; exact ancIdx_ne_physIdx s p
  have hcz : (torusStartCzEdges (Lx := Lx) (Ly := Ly)).filter
      (fun e ↦ e.1 ∈ sx ∧ e.2 ∈ sx) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun e he hm ↦ by
      rcases (hemem e).mp he with ⟨s, p, _, rfl⟩
      rcases hdisj with rfl | rfl <;> [exact Finset.notMem_empty p ((hmp p).mp hm.2);
        exact Finset.notMem_empty s ((hma s).mp hm.1)]
  rw [uStartTorus_eq, conjStarAlgAut_mul_apply, conjStarAlgAut_hadamardProd, hH,
    Finset.card_empty, pow_zero, one_smul, hxH, hzH, conjStarAlgAut_czProd _ hne, hcz,
    Finset.card_empty, pow_zero, one_smul]
  have hmem_e : ∀ (a u v : ExtQubit Lx Ly), u ≠ v →
      (a ∈ symmDiff (if u ∈ sx then ({v} : Finset _) else ∅) (if v ∈ sx then {u} else ∅) ↔
        (u ∈ sx ∧ a = v) ∨ (v ∈ sx ∧ a = u)) := fun a u v huv ↦ by
    by_cases hu : u ∈ sx <;> by_cases hv : v ∈ sx <;>
      simp only [hu, hv, ↓reduceIte, Finset.mem_symmDiff, Finset.mem_singleton,
        Finset.notMem_empty, not_false_eq_true, and_true, false_and, or_false, false_or, true_and]
    exact ⟨fun h ↦ h.elim (fun x ↦ Or.inl x.1) (fun x ↦ Or.inr x.1),
      fun h ↦ h.elim (fun x ↦ Or.inl ⟨x, fun h2 ↦ huv (h2.symm.trans x)⟩)
        (fun x ↦ Or.inr ⟨x, fun h2 ↦ huv (x.symm.trans h2)⟩)⟩
  congr 2; congr 1; ext k; rw [mem_symmDiffFold_iff]
  rcases eq_physIdx_or_ancIdx (Lx := Lx) (Ly := Ly) k with ⟨q, rfl⟩ | ⟨s, rfl⟩
  · have himg : (torusStartCzEdges (Lx := Lx) (Ly := Ly)).filter (fun e ↦ physIdx q ∈ symmDiff
          (if e.1 ∈ sx then ({e.2} : Finset (ExtQubit Lx Ly)) else ∅)
          (if e.2 ∈ sx then ({e.1} : Finset (ExtQubit Lx Ly)) else ∅)) =
        (szA.filter (fun s ↦ q ∈ startCzPhysNb s)).image (fun s ↦ (ancIdx s, physIdx q)) := by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, hemem, Finset.mem_image, Prod.mk.injEq]
      refine ⟨?_, fun ⟨s, ⟨hs, hq⟩, hu, hv⟩ ↦ ⟨⟨s, q, hq, hu.symm, hv.symm⟩, ?_⟩⟩
      · rintro ⟨⟨s, p, hp, rfl, rfl⟩, hm⟩
        rcases (hmem_e _ _ _ (ancIdx_ne_physIdx s p)).mp hm with ⟨hs, he⟩ | ⟨_, he⟩
        · exact ⟨s, ⟨(hma s).mp hs, physIdx_inj.mp he ▸ hp⟩, rfl, he⟩
        · exact absurd he (physIdx_ne_ancIdx q s)
      · rw [← hu, ← hv, hmem_e _ _ _ (ancIdx_ne_physIdx s q)]; exact Or.inl ⟨(hma s).mpr hs, rfl⟩
    rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ ancIdx_inj.mp (Prod.ext_iff.mp h).1),
      ← mem_symmDiffFold_iff]
    simp [Finset.mem_union, Finset.mem_image, physIdx_inj, ancIdx_ne_physIdx]
  · have himg : (torusStartCzEdges (Lx := Lx) (Ly := Ly)).filter (fun e ↦ ancIdx s ∈ symmDiff
          (if e.1 ∈ sx then ({e.2} : Finset (ExtQubit Lx Ly)) else ∅)
          (if e.2 ∈ sx then ({e.1} : Finset (ExtQubit Lx Ly)) else ∅)) =
        (sxP.filter (fun p ↦ s ∈ startCzAncNb p)).image (fun p ↦ (ancIdx s, physIdx p)) := by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, hemem, Finset.mem_image, Prod.mk.injEq]
      refine ⟨?_, fun ⟨p, ⟨hp, hsp⟩, hu, hv⟩ ↦
        ⟨⟨s, p, (mem_startCzAncNb_iff p s).mp hsp, hu.symm, hv.symm⟩, ?_⟩⟩
      · rintro ⟨⟨s', p, hp, rfl, rfl⟩, hm⟩
        rcases (hmem_e _ _ _ (ancIdx_ne_physIdx s' p)).mp hm with ⟨_, he⟩ | ⟨hpp, he⟩
        · exact absurd he (ancIdx_ne_physIdx s p)
        · obtain rfl := ancIdx_inj.mp he
          exact ⟨p, ⟨(hmp p).mp hpp, (mem_startCzAncNb_iff p s).mpr hp⟩, rfl, rfl⟩
      · rw [← hu, ← hv, hmem_e _ _ _ (ancIdx_ne_physIdx s p)]; exact Or.inr ⟨(hmp p).mpr hp, rfl⟩
    rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ physIdx_inj.mp (Prod.ext_iff.mp h).2),
      ← mem_symmDiffFold_iff]
    simp [Finset.mem_union, Finset.mem_image, ancIdx_inj, physIdx_ne_ancIdx]

/-- Action of `uStartTorus` on a physical $X_q$ operator (`eqn:fusion_step_xm_torus`). -/
theorem conjStarAlgAut_uStartTorus_extX (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (q : TorusSite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uStartTorus (extX q) =
      extX q * pauliZProd ((startCzAncNb q).image ancIdx) := by
  classical
  have h := conjStarAlgAut_uStartTorus_pauliWord hLx hLy {q} ∅ ∅ (Or.inr rfl)
  simp only [Finset.image_singleton, Finset.image_empty, Finset.union_empty, pauliXProd_singleton,
    pauliZProd_empty, mul_one, ← extX_def, symmDiffFold_empty, Finset.empty_union,
    symmDiffFold_singleton] at h
  rw [← Finset.bot_eq_empty, bot_symmDiff] at h
  exact h

/-- Action of `uStartTorus` on a boundary ancilla $Z$ operator (`eqn:fusion_step_xm_torus`). -/
theorem conjStarAlgAut_uStartTorus_ancZ (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (s : BoundarySite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uStartTorus (ancZ s) =
      ancX s * pauliZProd ((startCzPhysNb s).image physIdx) := by
  classical
  have h := conjStarAlgAut_uStartTorus_pauliWord hLx hLy ∅ ∅ {s} (Or.inl rfl)
  rw [Finset.image_empty, Finset.image_singleton, Finset.empty_union, pauliXProd_empty, one_mul,
    pauliZProd_singleton, pauliXProd_singleton, ← ancZ_def, ← ancX_def, symmDiffFold_singleton,
    symmDiffFold_empty, Finset.image_empty, Finset.union_empty, ← Finset.bot_eq_empty,
    bot_symmDiff] at h
  exact h

/-- Action of `uStartTorus` on `extPlaquette q` (`eqn:fusion_step_xm_torus`). -/
theorem conjStarAlgAut_uStartTorus_extPlaquette (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (q : TorusSite Lx Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      uStartTorus (extPlaquette q) =
      if h : q.1 = 0 ∨ q.2 = 0 then
        ancX ⟨q, h⟩ * pauliZProd ((flipCzPhysNb ⟨q, h⟩).image physIdx)
      else extBarePlaquette q := by
  classical
  by_cases h : q.1 = 0 ∨ q.2 = 0
  · let s : BoundarySite Lx Ly := ⟨q, h⟩
    have hlhs : extPlaquette q =
        pauliZProd ((plaquetteCorners q).image physIdx ∪ ({s} : Finset _).image ancIdx) := by
      rw [extPlaquette_eq_pauliZProd, dite_eq_left h,
        Finset.image_singleton, Finset.union_comm, ← Finset.insert_eq]
    have hp :=
      conjStarAlgAut_uStartTorus_pauliWord hLx hLy ∅ (plaquetteCorners q) {s} (Or.inl rfl)
    rw [Finset.image_empty, pauliXProd_empty, one_mul, ← hlhs, Finset.empty_union,
      Finset.image_singleton, pauliXProd_singleton, ← ancX_def, symmDiffFold_singleton,
      symmDiffFold_empty, Finset.image_empty, Finset.union_empty] at hp
    have hset : symmDiff ((plaquetteCorners q).image physIdx) ((startCzPhysNb s).image physIdx) =
        (flipCzPhysNb s).image physIdx := by
      rw [symmDiff_image (physIdx_injective Lx Ly),
        ← flipCzPhysNb_symmDiff_plaquetteCorners hLx hLy s, symmDiff_comm (flipCzPhysNb s),
        show (s : TorusSite Lx Ly) = q from rfl, ← symmDiff_assoc, symmDiff_self, bot_symmDiff]
    rw [hp, hset, dite_eq_left h]
  · have hp := conjStarAlgAut_uStartTorus_pauliWord hLx hLy ∅ (plaquetteCorners q) ∅ (Or.inl rfl)
    simp only [Finset.image_empty, Finset.union_empty, pauliXProd_empty, one_mul,
      symmDiffFold_empty] at hp
    rw [← Finset.bot_eq_empty, symmDiff_bot, ← extBarePlaquette_eq_pauliZProd,
      ← extPlaquette_of_notMem h] at hp
    rw [hp, dite_eq_right h, ← extPlaquette_of_notMem h]

private lemma startCzAncNb_eq_empty_of_ne_one {q : TorusSite Lx Ly}
    (hqx : q.1 ≠ 1) (hqy : q.2 ≠ 1) (hq10 : q ≠ (1, 0)) (hq01 : q ≠ (0, 1)) :
    startCzAncNb (Lx := Lx) (Ly := Ly) q = ∅ := by
  ext ⟨⟨sx, sy⟩, hs⟩
  simp only [mem_startCzAncNb_iff, startCzPhysNb_def, Finset.notMem_empty, iff_false]
  split_ifs with h0 hy0
  · exact fun h ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact hq10 h
      · exact hq01 h
      · exact hqx (congr_arg Prod.fst h)
  · simp [Prod.ext_iff, hqy]
  · simp [Prod.ext_iff, hqx]

lemma startCzAncNb_00 (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    startCzAncNb (Lx := Lx) (Ly := Ly) (0, 0) = ∅ := by
  have hx1 := zmod_one_ne_zero' (n := Lx) (by omega)
  have hy1 := zmod_one_ne_zero' (n := Ly) (by omega)
  exact startCzAncNb_eq_empty_of_ne_one hx1.symm hy1.symm
    (fun h ↦ hx1 (Prod.ext_iff.mp h).1.symm) (fun h ↦ hy1 (Prod.ext_iff.mp h).2.symm)

lemma startCzAncNb_10 (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    startCzAncNb (Lx := Lx) (Ly := Ly) (1, 0) =
      {⟨(0, 0), Or.inl rfl⟩, ⟨(0, -1), Or.inl rfl⟩} := by
  have hx1 := zmod_one_ne_zero' (n := Lx) (by omega)
  have hy1 := zmod_one_ne_zero' (n := Ly) (by omega)
  have hyneg : (-1 : ZMod Ly) ≠ 0 := neg_ne_zero.mpr hy1
  ext ⟨⟨sx, sy⟩, hs⟩
  simp only [mem_startCzAncNb_iff, startCzPhysNb_def, Finset.mem_insert, Finset.mem_singleton,
    Subtype.ext_iff, Prod.ext_iff]
  constructor
  · intro h; split_ifs at h with h0 hy0
    · left; exact h0
    · exfalso; simp [Prod.ext_iff, hy1.symm] at h
    · have hx0 : sx = 0 := hs.resolve_right hy0
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, true_and] at h
      rcases h with rfl | h
      · exact absurd rfl hy0
      · right; exact ⟨hx0, eq_neg_of_add_eq_zero_left h.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp
    · simp [hyneg]

lemma startCzAncNb_01 (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    startCzAncNb (Lx := Lx) (Ly := Ly) (0, 1) =
      {⟨(0, 0), Or.inl rfl⟩, ⟨(-1, 0), Or.inr rfl⟩} := by
  have hx1 := zmod_one_ne_zero' (n := Lx) (by omega)
  have hy1 := zmod_one_ne_zero' (n := Ly) (by omega)
  have hxneg : (-1 : ZMod Lx) ≠ 0 := neg_ne_zero.mpr hx1
  ext ⟨⟨sx, sy⟩, hs⟩
  simp only [mem_startCzAncNb_iff, startCzPhysNb_def, Finset.mem_insert, Finset.mem_singleton,
    Subtype.ext_iff, Prod.ext_iff]
  constructor
  · intro h; split_ifs at h with h0 hy0
    · left; exact h0
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at h
      rcases h with h | h
      · exact absurd ⟨h.1.symm, hy0⟩ h0
      · right; exact ⟨eq_neg_of_add_eq_zero_left h.1.symm, hy0⟩
    · exfalso; simp [Prod.ext_iff, hx1.symm] at h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp
    · simp [hxneg]

lemma startCzAncNb_x0 (_hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) {k : ZMod Lx} (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    startCzAncNb (Lx := Lx) (Ly := Ly) (k, 0) = ∅ := by
  have hy1 := zmod_one_ne_zero' (n := Ly) (by omega)
  exact startCzAncNb_eq_empty_of_ne_one hk1 hy1.symm
    (fun h ↦ hk1 (Prod.ext_iff.mp h).1) (fun h ↦ hk0 (Prod.ext_iff.mp h).1)

lemma startCzAncNb_0y (hLx : 3 ≤ Lx) (_hLy : 3 ≤ Ly) {k : ZMod Ly} (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    startCzAncNb (Lx := Lx) (Ly := Ly) (0, k) = ∅ := by
  have hx1 := zmod_one_ne_zero' (n := Lx) (by omega)
  exact startCzAncNb_eq_empty_of_ne_one hx1.symm hk1
    (fun h ↦ hk0 (Prod.ext_iff.mp h).2) (fun h ↦ hk1 (Prod.ext_iff.mp h).2)

lemma startCzAncNb_11 (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    startCzAncNb (Lx := Lx) (Ly := Ly) (1, 1) =
      {⟨(0, 0), Or.inl rfl⟩, ⟨(1, 0), Or.inr rfl⟩, ⟨(0, 1), Or.inl rfl⟩} := by
  have hx1 := zmod_one_ne_zero' (n := Lx) (by omega)
  have hy1 := zmod_one_ne_zero' (n := Ly) (by omega)
  ext ⟨⟨sx, sy⟩, hs⟩
  simp only [mem_startCzAncNb_iff, startCzPhysNb_def, Finset.mem_insert, Finset.mem_singleton,
    Subtype.ext_iff, Prod.ext_iff]
  constructor
  · intro h; split_ifs at h with h0 hy0
    · left; exact h0
    · right; left; refine ⟨?_, hy0⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, and_true] at h
      rcases h with h | h
      · exact h.symm
      · exfalso; have hsx : sx = 0 := by linear_combination -h
        exact h0 ⟨hsx, hy0⟩
    · have hx0 : sx = 0 := hs.resolve_right hy0
      right; right; refine ⟨hx0, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, true_and] at h
      rcases h with h | h
      · exact h.symm
      · exfalso; have hsy : sy = 0 := by linear_combination -h
        exact hy0 hsy
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp
    · simp [hx1]
    · simp [hy1]

lemma startCzAncNb_x1 (hLx : 3 ≤ Lx) (_hLy : 3 ≤ Ly) {k : ZMod Lx} (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    startCzAncNb (Lx := Lx) (Ly := Ly) (k, 1) =
      {⟨(k, 0), Or.inr rfl⟩, ⟨(k - 1, 0), Or.inr rfl⟩} := by
  have hx1 := zmod_one_ne_zero' (n := Lx) (by omega)
  ext ⟨⟨sx, sy⟩, hs⟩
  simp only [mem_startCzAncNb_iff, startCzPhysNb_def, Finset.mem_insert, Finset.mem_singleton,
    Subtype.ext_iff, Prod.ext_iff]
  constructor
  · intro h; split_ifs at h with h0 hy0
    · exfalso; simp [Prod.ext_iff, hk0, hk1] at h
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, and_true] at h
      rcases h with h | h
      · left; exact ⟨h.symm, hy0⟩
      · right; exact ⟨by linear_combination -h, hy0⟩
    · exfalso; simp [Prod.ext_iff, hk1] at h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [hk0]
    · have hkm1 : k - 1 ≠ 0 := sub_ne_zero.mpr hk1
      simp [hkm1]

lemma startCzAncNb_1y (_hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) {k : ZMod Ly} (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    startCzAncNb (Lx := Lx) (Ly := Ly) (1, k) =
      {⟨(0, k), Or.inl rfl⟩, ⟨(0, k - 1), Or.inl rfl⟩} := by
  have hy1 := zmod_one_ne_zero' (n := Ly) (by omega)
  ext ⟨⟨sx, sy⟩, hs⟩
  simp only [mem_startCzAncNb_iff, startCzPhysNb_def, Finset.mem_insert, Finset.mem_singleton,
    Subtype.ext_iff, Prod.ext_iff]
  constructor
  · intro h; split_ifs at h with h0 hy0
    · exfalso; simp [Prod.ext_iff, hk0, hk1] at h
    · exfalso; simp [Prod.ext_iff, hk1] at h
    · have hx0 : sx = 0 := hs.resolve_right hy0
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, true_and] at h
      rcases h with h | h
      · left; exact ⟨hx0, h.symm⟩
      · right; exact ⟨hx0, by linear_combination -h⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [hk0]
    · have hkm1 : k - 1 ≠ 0 := sub_ne_zero.mpr hk1
      simp [hkm1]

lemma startCzAncNb_bulk {q : TorusSite Lx Ly} (_hq0x : q.1 ≠ 0) (hq1x : q.1 ≠ 1)
    (_hq0y : q.2 ≠ 0) (hq1y : q.2 ≠ 1) :
    startCzAncNb (Lx := Lx) (Ly := Ly) q = ∅ :=
  startCzAncNb_eq_empty_of_ne_one hq1x hq1y
    (fun h ↦ hq1x (Prod.ext_iff.mp h).1) (fun h ↦ hq1y (Prod.ext_iff.mp h).2)

lemma sum_torusSite_decompose (hLy : 2 ≤ Ly) (hLxLy : Ly ≤ Lx)
    {M : Type*} [AddCommMonoid M] (f : TorusSite Lx Ly → M) :
    (∑ q : TorusSite Lx Ly, f q) =
      f (0, 0) + f (1, 0) + f (0, 1) +
        (∑ k ∈ Finset.Ico 2 Lx, f ((k : ZMod Lx), 0)) +
        (∑ k ∈ Finset.Ico 2 Ly, f (0, (k : ZMod Ly))) +
        (∑ q ∈ torusLayer 1 \ torusL0, f q) +
        (∑ l ∈ Finset.Ico 2 Ly, ∑ q ∈ torusLayer l \ torusL0, f q) := by
  classical
  have hL0 : (torusL0 : Finset (TorusSite Lx Ly)) =
      insert (0, 0) (insert (1, 0) (insert (0, 1)
        (((Finset.Ico 2 Lx).image (fun k : ℕ ↦ ((k : ZMod Lx), (0 : ZMod Ly)))) ∪
         ((Finset.Ico 2 Ly).image (fun k : ℕ ↦ ((0 : ZMod Lx), (k : ZMod Ly))))))) := by
    ext ⟨qx, qy⟩
    simp only [mem_torusL0, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_Ico, Prod.mk.injEq]
    constructor
    · rintro (rfl | rfl)
      · by_cases hy0 : qy = 0
        · exact Or.inl ⟨rfl, hy0⟩
        · by_cases hy1 : qy = 1
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, hy1⟩))
          · right; right; right; right
            refine ⟨qy.val, ⟨?_, ZMod.val_lt qy⟩, rfl, ZMod.natCast_zmod_val qy⟩
            have hlt := zmod_val_mem_Ico hy0
            have hne1 : qy.val ≠ 1 := fun hv ↦ hy1 (by rw [← ZMod.natCast_zmod_val qy, hv]; simp)
            omega
      · by_cases hx0 : qx = 0
        · exact Or.inl ⟨hx0, rfl⟩
        · by_cases hx1 : qx = 1
          · exact Or.inr (Or.inl ⟨hx1, rfl⟩)
          · right; right; right; left
            refine ⟨qx.val, ⟨?_, ZMod.val_lt qx⟩, ZMod.natCast_zmod_val qx, rfl⟩
            have hlt := zmod_val_mem_Ico hx0
            have hne1 : qx.val ≠ 1 := fun hv ↦ hx1 (by rw [← ZMod.natCast_zmod_val qx, hv]; simp)
            omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, _, rfl, rfl⟩ | ⟨k, _, rfl, rfl⟩) <;>
        simp
  have hx1 : (1 : ZMod Lx) ≠ 0 := zmod_one_ne_zero' (by omega)
  have hy1 : (1 : ZMod Ly) ≠ 0 := zmod_one_ne_zero' (by omega)
  have hsumL0 : (∑ q ∈ (torusL0 : Finset (TorusSite Lx Ly)), f q) =
      f (0, 0) + f (1, 0) + f (0, 1) +
        (∑ k ∈ Finset.Ico 2 Lx, f ((k : ZMod Lx), 0)) +
        (∑ k ∈ Finset.Ico 2 Ly, f (0, (k : ZMod Ly))) := by
    rw [hL0]
    have hnot0 : ((0 : ZMod Lx), (0 : ZMod Ly)) ∉
        insert ((1 : ZMod Lx), (0 : ZMod Ly)) (insert (0, 1)
          (((Finset.Ico 2 Lx).image (fun k : ℕ ↦ ((k : ZMod Lx), (0 : ZMod Ly)))) ∪
           ((Finset.Ico 2 Ly).image (fun k : ℕ ↦ ((0 : ZMod Lx), (k : ZMod Ly)))))) := by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Ico,
        not_or, not_exists, not_and]
      refine ⟨fun h ↦ hx1 (Prod.ext_iff.mp h).1.symm, fun h ↦ hy1 (Prod.ext_iff.mp h).2.symm,
        fun k hk h ↦ ?_, fun k hk h ↦ ?_⟩
      · have h1 := (Prod.ext_iff.mp h).1; dsimp at h1
        exact zmod_natCast_ne_zero (by omega) hk.2 h1
      · have h2 := (Prod.ext_iff.mp h).2; dsimp at h2
        exact zmod_natCast_ne_zero (by omega) hk.2 h2
    have hnot10 : ((1 : ZMod Lx), (0 : ZMod Ly)) ∉
        insert ((0 : ZMod Lx), (1 : ZMod Ly))
          (((Finset.Ico 2 Lx).image (fun k : ℕ ↦ ((k : ZMod Lx), (0 : ZMod Ly)))) ∪
           ((Finset.Ico 2 Ly).image (fun k : ℕ ↦ ((0 : ZMod Lx), (k : ZMod Ly))))) := by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Ico,
        not_or, not_exists, not_and]
      refine ⟨fun h ↦ hx1 (Prod.ext_iff.mp h).1, fun k hk h ↦ ?_, fun k _ h ↦ ?_⟩
      · have h1m : (1 : ℕ) ∈ Set.Icc (2 - 1) Lx := ⟨le_rfl, by omega⟩
        have hkm : k ∈ Set.Icc (2 - 1) Lx := ⟨by omega, hk.2.le⟩
        have := zmod_natCast_injOn_Icc (n := Lx) (a := 2) (b := Lx) (by omega) le_rfl
          h1m hkm (by simpa using (Prod.ext_iff.mp h).1.symm)
        omega
      · exact hx1 (Prod.ext_iff.mp h).1.symm
    have hnot01 : ((0 : ZMod Lx), (1 : ZMod Ly)) ∉
        ((Finset.Ico 2 Lx).image (fun k : ℕ ↦ ((k : ZMod Lx), (0 : ZMod Ly)))) ∪
         ((Finset.Ico 2 Ly).image (fun k : ℕ ↦ ((0 : ZMod Lx), (k : ZMod Ly)))) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico, not_or,
        not_exists, not_and]
      refine ⟨fun k _ h ↦ ?_, fun k hk h ↦ ?_⟩
      · have h2 := (Prod.ext_iff.mp h).2; dsimp at h2; exact hy1 h2.symm
      · have h1m : (1 : ℕ) ∈ Set.Icc (2 - 1) Ly := ⟨le_rfl, by omega⟩
        have hkm : k ∈ Set.Icc (2 - 1) Ly := ⟨by omega, hk.2.le⟩
        have := zmod_natCast_injOn_Icc (n := Ly) (a := 2) (b := Ly) (by omega) le_rfl
          h1m hkm (by simpa using (Prod.ext_iff.mp h).2.symm)
        omega
    have hdisjLR : Disjoint
        ((Finset.Ico 2 Lx).image (fun k : ℕ ↦ ((k : ZMod Lx), (0 : ZMod Ly))))
        ((Finset.Ico 2 Ly).image (fun k : ℕ ↦ ((0 : ZMod Lx), (k : ZMod Ly)))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨k₁, hk₁, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨k₂, hk₂, he⟩
      rw [Finset.mem_Ico] at hk₁
      exact zmod_natCast_ne_zero (by omega) hk₁.2 (Prod.ext_iff.mp he).1.symm
    rw [Finset.sum_insert hnot0, Finset.sum_insert hnot10, Finset.sum_insert hnot01,
      Finset.sum_union hdisjLR]
    rw [Finset.sum_image (f := f) (fun a ha b hb h ↦ zmod_natCast_injOn_Icc (n := Lx) (a := 2)
      (b := Lx) (by omega) le_rfl ⟨by linarith [(Finset.mem_Ico.mp ha).1],
        (Finset.mem_Ico.mp ha).2.le⟩ ⟨by linarith [(Finset.mem_Ico.mp hb).1],
        (Finset.mem_Ico.mp hb).2.le⟩ (Prod.ext_iff.mp h).1)]
    rw [Finset.sum_image (f := f) (fun a ha b hb h ↦ zmod_natCast_injOn_Icc (n := Ly) (a := 2)
      (b := Ly) (by omega) le_rfl ⟨by linarith [(Finset.mem_Ico.mp ha).1],
        (Finset.mem_Ico.mp ha).2.le⟩ ⟨by linarith [(Finset.mem_Ico.mp hb).1],
        (Finset.mem_Ico.mp hb).2.le⟩ (Prod.ext_iff.mp h).2)]
    abel
  have hIco : Finset.Ico 1 Ly = insert 1 (Finset.Ico 2 Ly) := by
    ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot1 : (1 : ℕ) ∉ Finset.Ico 2 Ly := by simp
  have hdisjAll : Disjoint (torusL0 : Finset (TorusSite Lx Ly))
      ((Finset.Ico 1 Ly).biUnion (fun k ↦ torusLayer k \ torusL0)) := by
    rw [Finset.disjoint_biUnion_right]
    exact fun k _ ↦ disjoint_torusL0_torusLayer_sdiff k
  calc (∑ q : TorusSite Lx Ly, f q)
      = ∑ q ∈ (torusL0 : Finset (TorusSite Lx Ly)) ∪
          (Finset.Ico 1 Ly).biUnion (fun k ↦ torusLayer k \ torusL0), f q := by
        rw [torusL0_union_biUnion_torusLayer hLxLy]
    _ = (∑ q ∈ (torusL0 : Finset (TorusSite Lx Ly)), f q) +
          ∑ q ∈ (Finset.Ico 1 Ly).biUnion (fun k ↦ torusLayer k \ torusL0), f q :=
        Finset.sum_union hdisjAll
    _ = (∑ q ∈ (torusL0 : Finset (TorusSite Lx Ly)), f q) +
          ∑ l ∈ Finset.Ico 1 Ly, ∑ q ∈ torusLayer l \ torusL0, f q := by
        rw [Finset.sum_biUnion (fun x hx y hy hxy ↦
          pairwiseDisjoint_torusLayer_sdiff (Finset.mem_Ico.mp hx) (Finset.mem_Ico.mp hy) hxy)]
    _ = _ := by
        rw [hsumL0, hIco, Finset.sum_insert hnot1]
        abel

private lemma uStartTorus_term_00 (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (g : ℝ) :
    (g⁻¹ : ℂ) • Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
        uStartTorus (extPlaquette (0, 0)) +
      (g : ℂ) • Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
        uStartTorus (extX (0, 0)) =
      (g⁻¹ : ℂ) • (ancX ⟨(0, 0), Or.inl rfl⟩ * extZ (0, 0)) + (g : ℂ) • extX (0, 0) := by
  rw [conjStarAlgAut_uStartTorus_extPlaquette hLx hLy, dite_eq_left (Or.inl rfl),
    conjStarAlgAut_uStartTorus_extX hLx hLy, startCzAncNb_00 hLx hLy, flipCzPhysNb_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.image_singleton, pauliZProd_singleton,
    ← extZ_def, Finset.image_empty, pauliZProd_empty, mul_one]

private lemma uStartTorus_term_10 (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (g : ℝ) :
    (g⁻¹ : ℂ) • Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
        uStartTorus (extPlaquette (1, 0)) +
      (g : ℂ) • Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
        uStartTorus (extX (1, 0)) =
      (g⁻¹ : ℂ) • (ancX ⟨(1, 0), Or.inr rfl⟩ * extZ (1, 0) * extZ (2, 0)) +
        (g : ℂ) • (extX (1, 0) * ancZ ⟨(0, -1), Or.inl rfl⟩ * ancZ ⟨(0, 0), Or.inl rfl⟩) := by
  have hx1 : (1 : ZMod Lx) ≠ 0 := zmod_one_ne_zero' (by omega)
  have hy1 : (1 : ZMod Ly) ≠ 0 := zmod_one_ne_zero' (by omega)
  rw [conjStarAlgAut_uStartTorus_extPlaquette hLx hLy, dite_eq_left (Or.inr rfl),
    conjStarAlgAut_uStartTorus_extX hLx hLy, startCzAncNb_10 hLx hLy, flipCzPhysNb_def]
  have hne0 : ((1 : ZMod Lx), (0 : ZMod Ly)) ≠ (0, 0) := fun h ↦ hx1 (Prod.ext_iff.mp h).1
  simp only [hne0, ↓reduceIte, Finset.image_insert, Finset.image_singleton]
  have hneP : physIdx ((1 : ZMod Lx), (0 : ZMod Ly)) ≠ physIdx ((2 : ZMod Lx), 0) := fun h ↦
    hx1 (by linear_combination -(Prod.ext_iff.mp (physIdx_inj.mp h)).1)
  have h2 : ((1 : ZMod Lx), (0 : ZMod Ly)) + (1, 0) = ((2 : ZMod Lx), (0 : ZMod Ly)) := by
    ext <;> simp [one_add_one_eq_two]
  have hpz1 : pauliZProd {physIdx ((1 : ZMod Lx), (0 : ZMod Ly)),
      physIdx (((1 : ZMod Lx), (0 : ZMod Ly)) + (1, 0))} =
      extZ (1, 0) * extZ (2, 0) := by
    rw [h2, pauliZProd_insert_notMem (by simpa using hneP), pauliZProd_singleton,
      extZ_def, extZ_def]
  have hneA : ancIdx (Lx := Lx) (Ly := Ly) ⟨((0 : ZMod Lx), (-1 : ZMod Ly)), Or.inl rfl⟩ ≠
      ancIdx ⟨(0, 0), Or.inl rfl⟩ := fun h ↦
    hy1 (neg_eq_zero.mp (Prod.ext_iff.mp (Subtype.ext_iff.mp (ancIdx_inj.mp h))).2)
  have hpz2 : pauliZProd {ancIdx (Lx := Lx) (Ly := Ly) ⟨(0, 0), Or.inl rfl⟩,
      ancIdx (Lx := Lx) (Ly := Ly) ⟨(0, -1), Or.inl rfl⟩} =
      ancZ (Lx := Lx) (Ly := Ly) ⟨(0, -1), Or.inl rfl⟩ *
        ancZ (Lx := Lx) (Ly := Ly) ⟨(0, 0), Or.inl rfl⟩ := by
    rw [Finset.pair_comm, pauliZProd_insert_notMem (by simpa using hneA),
      pauliZProd_singleton, ancZ_def, ancZ_def]
  rw [hpz1, hpz2, mul_assoc, mul_assoc]

private lemma uStartTorus_term_01 (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (g : ℝ) :
    (g⁻¹ : ℂ) • Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
        uStartTorus (extPlaquette (0, 1)) +
      (g : ℂ) • Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
        uStartTorus (extX (0, 1)) =
      (g⁻¹ : ℂ) • (ancX ⟨(0, 1), Or.inl rfl⟩ * extZ (0, 1) * extZ (0, 2)) +
        (g : ℂ) • (extX (0, 1) * ancZ ⟨(-1, 0), Or.inr rfl⟩ * ancZ ⟨(0, 0), Or.inl rfl⟩) := by
  have hx1 : (1 : ZMod Lx) ≠ 0 := zmod_one_ne_zero' (by omega)
  have hy1 : (1 : ZMod Ly) ≠ 0 := zmod_one_ne_zero' (by omega)
  rw [conjStarAlgAut_uStartTorus_extPlaquette hLx hLy, dite_eq_left (Or.inl rfl),
    conjStarAlgAut_uStartTorus_extX hLx hLy, startCzAncNb_01 hLx hLy, flipCzPhysNb_def]
  have hne0 : ((0 : ZMod Lx), (1 : ZMod Ly)) ≠ (0, 0) := fun h ↦ hy1 (Prod.ext_iff.mp h).2
  simp only [hne0, ↓reduceIte, hy1, Finset.image_insert, Finset.image_singleton]
  have hneP : physIdx ((0 : ZMod Lx), (1 : ZMod Ly)) ≠ physIdx (0, (2 : ZMod Ly)) := fun h ↦
    have h2 : (1 : ZMod Ly) + 1 = (2 : ZMod Ly) := one_add_one_eq_two
    hy1 (by linear_combination -(Prod.ext_iff.mp (physIdx_inj.mp h)).2)
  have h2 : ((0 : ZMod Lx), (1 : ZMod Ly)) + (0, 1) = ((0 : ZMod Lx), (2 : ZMod Ly)) := by
    ext <;> simp [one_add_one_eq_two]
  have hpz1 : pauliZProd {physIdx ((0 : ZMod Lx), (1 : ZMod Ly)),
      physIdx (((0 : ZMod Lx), (1 : ZMod Ly)) + (0, 1))} =
      extZ (0, 1) * extZ (0, 2) := by
    rw [h2, pauliZProd_insert_notMem (by simpa using hneP), pauliZProd_singleton,
      extZ_def, extZ_def]
  have hneA : ancIdx (Lx := Lx) (Ly := Ly) ⟨((-1 : ZMod Lx), (0 : ZMod Ly)), Or.inr rfl⟩ ≠
      ancIdx ⟨(0, 0), Or.inl rfl⟩ := fun h ↦
    hx1 (neg_eq_zero.mp (Prod.ext_iff.mp (Subtype.ext_iff.mp (ancIdx_inj.mp h))).1)
  have hpz2 : pauliZProd {ancIdx (Lx := Lx) (Ly := Ly) ⟨(0, 0), Or.inl rfl⟩,
      ancIdx (Lx := Lx) (Ly := Ly) ⟨(-1, 0), Or.inr rfl⟩} =
      ancZ (Lx := Lx) (Ly := Ly) ⟨(-1, 0), Or.inr rfl⟩ *
        ancZ (Lx := Lx) (Ly := Ly) ⟨(0, 0), Or.inl rfl⟩ := by
    rw [Finset.pair_comm, pauliZProd_insert_notMem (by simpa using hneA),
      pauliZProd_singleton, ancZ_def, ancZ_def]
  rw [hpz1, hpz2, mul_assoc, mul_assoc]

private lemma uStartTorus_sum_x0 (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (g : ℝ) :
    ∑ k ∈ Finset.Ico 2 Lx,
      ((g⁻¹ : ℂ) • Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uStartTorus
          (extPlaquette ((k : ZMod Lx), 0)) +
        (g : ℂ) • Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uStartTorus
          (extX ((k : ZMod Lx), 0))) =
      ∑ k ∈ Finset.Ico 2 Lx,
        ((g⁻¹ : ℂ) • (ancX ⟨((k : ZMod Lx), 0), Or.inr rfl⟩ *
            extZ ((k : ZMod Lx), 0) * extZ (((k + 1 : ℕ) : ZMod Lx), 0)) +
          (g : ℂ) • extX ((k : ZMod Lx), 0)) := by
  have hx1 : (1 : ZMod Lx) ≠ 0 := zmod_one_ne_zero' (by omega)
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hk0 : (k : ZMod Lx) ≠ 0 := zmod_natCast_ne_zero (by omega) hk.2
  have hk1 : (k : ZMod Lx) ≠ 1 := fun h ↦ by
    have hv := congr_arg ZMod.val h
    rw [ZMod.val_natCast_of_lt hk.2, ZMod.val_one'' (by omega)] at hv; omega
  have hne0 : ((k : ZMod Lx), (0 : ZMod Ly)) ≠ (0, 0) := fun h ↦ hk0 (Prod.ext_iff.mp h).1
  have hneP : physIdx ((k : ZMod Lx), (0 : ZMod Ly)) ≠
      physIdx (((k + 1 : ℕ) : ZMod Lx), 0) := fun h ↦ by
    have h1 := (Prod.ext_iff.mp (physIdx_inj.mp h)).1
    have hadd : ((k + 1 : ℕ) : ZMod Lx) = (k : ZMod Lx) + 1 := by push_cast; rfl
    rw [hadd] at h1; exact hx1 (by linear_combination -h1)
  rw [conjStarAlgAut_uStartTorus_extPlaquette hLx hLy, dite_eq_left (Or.inr rfl),
    conjStarAlgAut_uStartTorus_extX hLx hLy, startCzAncNb_x0 hLx hLy hk0 hk1,
    Finset.image_empty, pauliZProd_empty, mul_one, flipCzPhysNb_def]
  simp only [hne0, ↓reduceIte, Finset.image_insert, Finset.image_singleton]
  have hplus : ((k : ZMod Lx), (0 : ZMod Ly)) + (1, 0) = (((k + 1 : ℕ) : ZMod Lx), 0) := by
    ext <;> simp [Nat.cast_add]
  rw [hplus, pauliZProd_insert_notMem (by simpa using hneP), pauliZProd_singleton,
    extZ_def, extZ_def, mul_assoc]

private lemma uStartTorus_sum_0y (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (g : ℝ) :
    ∑ k ∈ Finset.Ico 2 Ly,
      ((g⁻¹ : ℂ) • Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uStartTorus
          (extPlaquette (0, (k : ZMod Ly))) +
        (g : ℂ) • Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uStartTorus
          (extX (0, (k : ZMod Ly)))) =
      ∑ k ∈ Finset.Ico 2 Ly,
        ((g⁻¹ : ℂ) • (ancX ⟨(0, (k : ZMod Ly)), Or.inl rfl⟩ *
            extZ (0, (k : ZMod Ly)) * extZ (0, ((k + 1 : ℕ) : ZMod Ly))) +
          (g : ℂ) • extX (0, (k : ZMod Ly))) := by
  have hy1 : (1 : ZMod Ly) ≠ 0 := zmod_one_ne_zero' (by omega)
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hk0 : (k : ZMod Ly) ≠ 0 := zmod_natCast_ne_zero (by omega) hk.2
  have hk1 : (k : ZMod Ly) ≠ 1 := fun h ↦ by
    have hv := congr_arg ZMod.val h
    rw [ZMod.val_natCast_of_lt hk.2, ZMod.val_one'' (by omega)] at hv; omega
  have hne0 : ((0 : ZMod Lx), (k : ZMod Ly)) ≠ (0, 0) := fun h ↦ hk0 (Prod.ext_iff.mp h).2
  have hneP : physIdx ((0 : ZMod Lx), (k : ZMod Ly)) ≠
      physIdx (0, ((k + 1 : ℕ) : ZMod Ly)) := fun h ↦ by
    have h1 := (Prod.ext_iff.mp (physIdx_inj.mp h)).2
    have hadd : ((k + 1 : ℕ) : ZMod Ly) = (k : ZMod Ly) + 1 := by push_cast; rfl
    rw [hadd] at h1; exact hy1 (by linear_combination -h1)
  rw [conjStarAlgAut_uStartTorus_extPlaquette hLx hLy, dite_eq_left (Or.inl rfl),
    conjStarAlgAut_uStartTorus_extX hLx hLy, startCzAncNb_0y hLx hLy hk0 hk1,
    Finset.image_empty, pauliZProd_empty, mul_one, flipCzPhysNb_def]
  simp only [hne0, hk0, ↓reduceIte, Finset.image_insert, Finset.image_singleton]
  have hplus : ((0 : ZMod Lx), (k : ZMod Ly)) + (0, 1) = (0, ((k + 1 : ℕ) : ZMod Ly)) := by
    ext <;> simp [Nat.cast_add]
  rw [hplus, pauliZProd_insert_notMem (by simpa using hneP), pauliZProd_singleton,
    extZ_def, extZ_def, mul_assoc]

private lemma uStartTorus_sum_L1 (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (g : ℝ) :
    ∑ q ∈ torusLayer 1 \ torusL0,
      ((g⁻¹ : ℂ) • Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uStartTorus
          (extPlaquette q) +
        (g : ℂ) • Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uStartTorus
          (extX q)) =
      ∑ q ∈ torusLayer 1 \ torusL0, ((g⁻¹ : ℂ) • extBarePlaquette q +
        (g : ℂ) • (extX q * pauliZProd ((startCzAncNb q).image ancIdx))) := by
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hnotL0 : ¬ (q.1 = 0 ∨ q.2 = 0) := mt (mem_torusL0 q).mpr (Finset.mem_sdiff.mp hq).2
  rw [conjStarAlgAut_uStartTorus_extPlaquette hLx hLy, dite_eq_right hnotL0,
    conjStarAlgAut_uStartTorus_extX hLx hLy]

private lemma uStartTorus_sum_bulk (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (g : ℝ) :
    ∑ l ∈ Finset.Ico 2 Ly, ∑ q ∈ torusLayer l \ torusL0,
      ((g⁻¹ : ℂ) • Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uStartTorus
          (extPlaquette q) +
        (g : ℂ) • Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uStartTorus
          (extX q)) =
      ∑ l ∈ Finset.Ico 2 Ly, ∑ q ∈ torusLayer l \ torusL0,
        ((g⁻¹ : ℂ) • extPlaquette q + (g : ℂ) • extX q) := by
  refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun q hq ↦ ?_
  rw [Finset.mem_Ico] at hl
  rw [mem_torusLayer_sdiff_torusL0 (by omega) hl.2] at hq
  have hq0x : q.1 ≠ 0 := fun h ↦ by rw [h, ZMod.val_zero] at hq; omega
  have hq0y : q.2 ≠ 0 := fun h ↦ by rw [h, ZMod.val_zero] at hq; omega
  have hq1x : q.1 ≠ 1 := fun h ↦ by rw [h, ZMod.val_one'' (by omega)] at hq; omega
  have hq1y : q.2 ≠ 1 := fun h ↦ by rw [h, ZMod.val_one'' (by omega)] at hq; omega
  have hnotL0 : ¬ (q.1 = 0 ∨ q.2 = 0) := by simp [hq0x, hq0y]
  rw [conjStarAlgAut_uStartTorus_extPlaquette hLx hLy, dite_eq_right hnotL0,
    ← extPlaquette_of_notMem hnotL0, conjStarAlgAut_uStartTorus_extX hLx hLy,
    startCzAncNb_bulk hq0x hq1x hq0y hq1y, Finset.image_empty, pauliZProd_empty, mul_one]

/-- Exact defect Hamiltonian after applying `uStartTorus` (`eqn:fusion_step_xm_torus`). -/
theorem conjStarAlgAut_uStartTorus_extXuMooreHam (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
      uStartTorus (extXuMooreHam g) =
      ((g⁻¹ : ℂ) • (ancX ⟨(0, 0), Or.inl rfl⟩ * extZ (0, 0)) + (g : ℂ) • extX (0, 0)) +
      ((g⁻¹ : ℂ) • (ancX ⟨(1, 0), Or.inr rfl⟩ * extZ (1, 0) * extZ (2, 0)) +
        (g : ℂ) • (extX (1, 0) * ancZ ⟨(0, -1), Or.inl rfl⟩ * ancZ ⟨(0, 0), Or.inl rfl⟩)) +
      ((g⁻¹ : ℂ) • (ancX ⟨(0, 1), Or.inl rfl⟩ * extZ (0, 1) * extZ (0, 2)) +
        (g : ℂ) • (extX (0, 1) * ancZ ⟨(-1, 0), Or.inr rfl⟩ * ancZ ⟨(0, 0), Or.inl rfl⟩)) +
      (∑ k ∈ Finset.Ico 2 Lx,
        ((g⁻¹ : ℂ) • (ancX ⟨((k : ZMod Lx), 0), Or.inr rfl⟩ *
            extZ ((k : ZMod Lx), 0) * extZ (((k + 1 : ℕ) : ZMod Lx), 0)) +
          (g : ℂ) • extX ((k : ZMod Lx), 0))) +
      (∑ k ∈ Finset.Ico 2 Ly,
        ((g⁻¹ : ℂ) • (ancX ⟨(0, (k : ZMod Ly)), Or.inl rfl⟩ *
            extZ (0, (k : ZMod Ly)) * extZ (0, ((k + 1 : ℕ) : ZMod Ly))) +
          (g : ℂ) • extX (0, (k : ZMod Ly)))) +
      (∑ q ∈ torusLayer 1 \ torusL0,
        ((g⁻¹ : ℂ) • extBarePlaquette q +
          (g : ℂ) • (extX q * pauliZProd ((startCzAncNb q).image ancIdx)))) +
      (∑ l ∈ Finset.Ico 2 Ly, ∑ q ∈ torusLayer l \ torusL0,
        ((g⁻¹ : ℂ) • extPlaquette q + (g : ℂ) • extX q)) := by
  have hLx : 3 ≤ Lx := by omega
  have hterm : ∀ q : TorusSite Lx Ly,
      Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uStartTorus
        ((g⁻¹ : ℂ) • extPlaquette q + (g : ℂ) • extX q) =
      (g⁻¹ : ℂ) • Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
          uStartTorus (extPlaquette q) +
        (g : ℂ) • Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly)
          uStartTorus (extX q) := fun q ↦ by
    rw [map_add, map_smul, map_smul]
  rw [extXuMooreHam_def, map_sum]
  simp_rw [hterm]
  rw [sum_torusSite_decompose (by omega) hLxLy]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (uStartTorus_term_00 hLx hLy g) (uStartTorus_term_10 hLx hLy g))
      (uStartTorus_term_01 hLx hLy g))
    (uStartTorus_sum_x0 hLx hLy g))
    (uStartTorus_sum_0y hLx hLy g))
    (uStartTorus_sum_L1 hLx hLy g))
    (uStartTorus_sum_bulk hLx hLy g)

end StartTorusAction

end Papers.arxiv_2512_21436
