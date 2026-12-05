module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Howes, "Limit profiles and cutoff
   for the Burnside process on Sylow double cosets", arXiv:2511.01058,
   https://arxiv.org/abs/2511.01058, DOI: https://doi.org/10.1007/s10959-026-01488-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01058.BlockConj

/-!
# Cycle-Support Count and Fixed-Point Decomposition of `S_{pk}^{h, g}`

This module implements Section 3.1.2 (Algorithm 2) of Howes (`arXiv:2511.01058v1`): for elements
`h, g ∈ sylowBlockSubgroup p k`, we define the cycle-support count `cycleSupportCount p k g`
(written $R(g)$ in the paper), prove that `R(g) = R(h)` whenever the double-coset stabilizer
fixed-point set `S_{pk}^{h, g}` is nonempty, construct the explicit bijection
`fixedByEquiv : S_{pk}^{h, g} ≃ Perm (Fin (p * (k - y))) × Perm (Fin y) × (Fin y → Fin p)`,
and deduce both `card_fixedBy_sylowBlockSubgroup` (`|S_{pk}^{h, g}| = ((k - y) * p)! * y! * p^y`)
and the log-size additivity law `doubleCosetSizeLog_fixedByEquiv` (`T(τ) = y + T'(ρ)`).

## Main declarations

In `Papers.arxiv_2511_01058`:
* `cycleIndices`, `cycleSupportCount`, `card_fixedPoints_sylowBlockSubgroup`,
  `cycleSupportCount_eq_of_nonempty_fixedBy`.
* `fixedByEquiv`, `card_fixedBy_sylowBlockSubgroup`, `doubleCosetSizeLog_fixedByEquiv`.

## Source correspondence

`main.tex` (`arXiv:2511.01058v1`):
* `\label{eq:R}`, `\label{alg:fixed-points}`: `cycleSupportCount`,
  `fixedByEquiv`, `card_fixedBy_sylowBlockSubgroup`.
* Section 3.2 (`\label{lem:dist-T}` decomposition): `doubleCosetSizeLog_fixedByEquiv`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2511_01058

/-! ### 4. Cycle-support count `R(g)` and fixed-point decomposition `S_{pk}^{h,g}` -/

section FixedByEquiv

variable (p k : ℕ)

/-- Finset of block indices where `g ∈ sylowBlockSubgroup p k` acts as a nontrivial `p`-cycle. -/
@[expose] noncomputable def cycleIndices [NeZero p] (g : sylowBlockSubgroup p k) :
    Finset (Fin k) :=
  @Finset.filter (Fin k) (fun j ↦ (sylowBlockMulEquiv p k).symm g j ≠ 1)
    (Classical.decPred _) Finset.univ

theorem cycleIndices_def [NeZero p] (g : sylowBlockSubgroup p k) :
    cycleIndices p k g =
      @Finset.filter (Fin k) (fun j ↦ (sylowBlockMulEquiv p k).symm g j ≠ 1)
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_cycleIndices_iff [NeZero p] (g : sylowBlockSubgroup p k) (j : Fin k) :
    j ∈ cycleIndices p k g ↔ (sylowBlockMulEquiv p k).symm g j ≠ 1 := by
  exact (@Finset.mem_filter (Fin k) (fun j ↦ (sylowBlockMulEquiv p k).symm g j ≠ 1)
    (Classical.decPred _) Finset.univ j).trans (and_iff_right (Finset.mem_univ j))

/-- Number `R(g)` of `p`-cycles in `g ∈ sylowBlockSubgroup p k`. -/
@[expose] noncomputable def cycleSupportCount [NeZero p] (g : sylowBlockSubgroup p k) : ℕ :=
  (cycleIndices p k g).card

theorem cycleSupportCount_def [NeZero p] (g : sylowBlockSubgroup p k) :
    cycleSupportCount p k g = (cycleIndices p k g).card := rfl

theorem cycleSupportCount_le [NeZero p] (g : sylowBlockSubgroup p k) :
    cycleSupportCount p k g ≤ k :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)

/-- An element `blockEquiv p k (j, i)` is fixed by `g : sylowBlockSubgroup p k` iff
`j ∉ cycleIndices p k g`. -/
theorem coe_apply_eq_self_iff [NeZero p] (g : sylowBlockSubgroup p k) (j : Fin k) (i : Fin p) :
    (g : Equiv.Perm (Fin (p * k))) (blockEquiv p k (j, i)) = blockEquiv p k (j, i) ↔
      j ∉ cycleIndices p k g := by
  rw [← blockShiftHom_sylowBlockMulEquiv_symm p k g, blockShiftHom_apply_blockEquiv,
    mem_cycleIndices_iff, not_not]
  constructor
  · intro h
    have h2 : finZModEquiv p i + ((sylowBlockMulEquiv p k).symm g j).toAdd = finZModEquiv p i := by
      simpa [(finZModEquiv p).apply_symm_apply] using
        congrArg (finZModEquiv p) (congrArg Prod.snd ((blockEquiv p k).injective h))
    exact Multiplicative.toAdd.injective (by simpa using h2)
  · intro h
    rw [h, toAdd_one, add_zero, (finZModEquiv p).symm_apply_apply]

/-- Cardinality of the fixed-point set of `g` on `Fin (p * k)` equals `(k - R(g)) * p`. -/
theorem card_fixedPoints_sylowBlockSubgroup [NeZero p] (g : sylowBlockSubgroup p k) :
    Fintype.card { x : Fin (p * k) // (g : Equiv.Perm (Fin (p * k))) x = x } =
      (k - cycleSupportCount p k g) * p := by
  classical
  have heq : Fintype.card { x : Fin (p * k) // (g : Equiv.Perm (Fin (p * k))) x = x } =
      Fintype.card (↥(Finset.univ \ cycleIndices p k g) × Fin p) := by
    refine Fintype.card_congr ?_
    refine
      { toFun := fun ⟨x, hx⟩ ↦
          ⟨⟨((blockEquiv p k).symm x).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
            intro hmem
            refine (coe_apply_eq_self_iff p k g ((blockEquiv p k).symm x).1
              ((blockEquiv p k).symm x).2).mp ?_ hmem
            have hx' : (g : Equiv.Perm (Fin (p * k))) x = x := hx
            simpa only [(blockEquiv p k).apply_symm_apply] using hx'⟩⟩,
            ((blockEquiv p k).symm x).2⟩
        invFun := fun ⟨⟨j, hj⟩, i⟩ ↦
          ⟨blockEquiv p k (j, i), (coe_apply_eq_self_iff p k g j i).mpr
            (Finset.mem_sdiff.mp hj).2⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext ((blockEquiv p k).apply_symm_apply x)
        right_inv := fun ⟨⟨j, _⟩, i⟩ ↦ by
          dsimp only
          have hpair : (blockEquiv p k).symm (blockEquiv p k (j, i)) = (j, i) :=
            (blockEquiv p k).symm_apply_apply (j, i)
          have h1 : ((blockEquiv p k).symm (blockEquiv p k (j, i))).1 = j :=
            congrArg Prod.fst hpair
          have h2 : ((blockEquiv p k).symm (blockEquiv p k (j, i))).2 = i :=
            congrArg Prod.snd hpair
          exact Prod.ext (Subtype.ext h1) h2 }
  rw [heq, Fintype.card_prod, Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin, cycleSupportCount_def]

/-- Whenever `S_{pk}^{h, g}` is nonempty (`p` prime), `g` and `h` have the same number of
`p`-cycles: `R(g) = R(h)`. -/
theorem cycleSupportCount_eq_of_nonempty_fixedBy [hp : Fact p.Prime]
    {h g : sylowBlockSubgroup p k}
    (hne : (MulAction.fixedBy (Equiv.Perm (Fin (p * k))) (h, g)).Nonempty) :
    cycleSupportCount p k g = cycleSupportCount p k h := by
  obtain ⟨τ, hτ⟩ := hne
  have hτ' : (h : Equiv.Perm (Fin (p * k))) * τ * (g : Equiv.Perm (Fin (p * k)))⁻¹ = τ := hτ
  have hfix : (h : Equiv.Perm (Fin (p * k))) * τ = τ * (g : Equiv.Perm (Fin (p * k))) :=
    mul_inv_eq_iff_eq_mul.mp hτ'
  have hbij : Fintype.card { x : Fin (p * k) // (g : Equiv.Perm (Fin (p * k))) x = x } =
      Fintype.card { y : Fin (p * k) // (h : Equiv.Perm (Fin (p * k))) y = y } := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨x, hx⟩ ↦ ⟨τ x, by
          have := Equiv.congr_fun hfix x
          change (h : Equiv.Perm (Fin (p * k))) (τ x) = τ ((g : Equiv.Perm (Fin (p * k))) x) at this
          rw [this, hx]⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨τ⁻¹ y, by
          have := Equiv.congr_fun hfix (τ⁻¹ y)
          change (h : Equiv.Perm (Fin (p * k))) (τ (τ⁻¹ y)) =
            τ ((g : Equiv.Perm (Fin (p * k))) (τ⁻¹ y)) at this
          have hττ : τ (τ⁻¹ y) = y := Equiv.apply_symm_apply τ y
          rw [hττ] at this
          exact τ.injective (this.symm.trans (hy.trans hττ.symm))⟩
        left_inv := fun ⟨x, _⟩ ↦ by simp
        right_inv := fun ⟨y, _⟩ ↦ by simp }
  rw [card_fixedPoints_sylowBlockSubgroup, card_fixedPoints_sylowBlockSubgroup] at hbij
  have hsub := Nat.eq_of_mul_eq_mul_right hp.out.pos hbij
  have hg := cycleSupportCount_le p k g
  have hh := cycleSupportCount_le p k h
  omega

private noncomputable def scaledPartEquiv (p k y : ℕ) [Fact p.Prime]
    (S : Finset (Fin k)) (c : Fin y → ZMod p) (hc : ∀ u, c u ≠ 0)
    (ι : Fin (k - y) ≃ ↥(Finset.univ \ S)) (α : Fin y ≃ ↥S) :
    Fin (p * (k - y)) ⊕ (Fin y × ZMod p) ≃ Fin (p * k) :=
  let eIdx : Fin (k - y) ⊕ Fin y ≃ Fin k :=
    { toFun := Sum.elim (fun a ↦ (ι a).1) (fun u ↦ (α u).1)
      invFun := fun j ↦
        if hj : j ∈ S then Sum.inr (α.symm ⟨j, hj⟩)
        else Sum.inl (ι.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)
      left_inv := fun x ↦ by
        rcases x with a | u
        · have ha : (ι a).1 ∉ S := (Finset.mem_sdiff.mp (ι a).2).2
          simp [ha]
        · simp [(α u).2]
      right_inv := fun j ↦ by
        by_cases hj : j ∈ S <;> simp [hj] }
  let eScale (u : Fin y) : ZMod p ≃ Fin p :=
    { toFun := fun z ↦ (finZModEquiv p).symm (c u * z)
      invFun := fun i ↦ (c u)⁻¹ * finZModEquiv p i
      left_inv := fun z ↦ by
        simp only [(finZModEquiv p).apply_symm_apply, ← mul_assoc, inv_mul_cancel₀ (hc u), one_mul]
      right_inv := fun i ↦ by
        simp only [← mul_assoc, mul_inv_cancel₀ (hc u), one_mul,
          (finZModEquiv p).symm_apply_apply] }
  let e1 : Fin (p * (k - y)) ⊕ (Fin y × ZMod p) ≃ (Fin (k - y) × Fin p) ⊕ (Fin y × Fin p) :=
    Equiv.sumCongr (blockEquiv p (k - y)).symm (Equiv.prodCongrRight eScale)
  let e2 : (Fin (k - y) × Fin p) ⊕ (Fin y × Fin p) ≃ (Fin (k - y) ⊕ Fin y) × Fin p :=
    (Equiv.sumProdDistrib (Fin (k - y)) (Fin y) (Fin p)).symm
  let e3 : (Fin (k - y) ⊕ Fin y) × Fin p ≃ Fin k × Fin p :=
    Equiv.prodCongr eIdx (Equiv.refl (Fin p))
  e1.trans (e2.trans (e3.trans (blockEquiv p k)))

private lemma scaledPartEquiv_inl (p k y : ℕ) [Fact p.Prime]
    (S : Finset (Fin k)) (c : Fin y → ZMod p) (hc : ∀ u, c u ≠ 0)
    (ι : Fin (k - y) ≃ ↥(Finset.univ \ S)) (α : Fin y ≃ ↥S)
    (a : Fin (p * (k - y))) :
    scaledPartEquiv p k y S c hc ι α (.inl a) =
      blockEquiv p k ((ι ((blockEquiv p (k - y)).symm a).1).1, ((blockEquiv p (k - y)).symm a).2) :=
  rfl

private lemma scaledPartEquiv_inr (p k y : ℕ) [Fact p.Prime]
    (S : Finset (Fin k)) (c : Fin y → ZMod p) (hc : ∀ u, c u ≠ 0)
    (ι : Fin (k - y) ≃ ↥(Finset.univ \ S)) (α : Fin y ≃ ↥S)
    (u : Fin y) (z : ZMod p) :
    scaledPartEquiv p k y S c hc ι α (.inr (u, z)) =
      blockEquiv p k ((α u).1, (finZModEquiv p).symm (c u * z)) :=
  rfl

private def stdBlockShiftPerm (p y kMinusY : ℕ) :
    Equiv.Perm (Fin (p * kMinusY) ⊕ (Fin y × ZMod p)) where
  toFun := Sum.elim Sum.inl (fun puz ↦ Sum.inr (puz.1, puz.2 + 1))
  invFun := Sum.elim Sum.inl (fun puz ↦ Sum.inr (puz.1, puz.2 - 1))
  left_inv x := by rcases x with a | ⟨u, z⟩ <;> simp
  right_inv x := by rcases x with a | ⟨u, z⟩ <;> simp

private lemma stdBlockShiftPerm_inl (p y kMinusY : ℕ) (a : Fin (p * kMinusY)) :
    stdBlockShiftPerm p y kMinusY (.inl a) = .inl a := rfl

private lemma stdBlockShiftPerm_inr (p y kMinusY : ℕ) (u : Fin y) (z : ZMod p) :
    stdBlockShiftPerm p y kMinusY (.inr (u, z)) = .inr (u, z + 1) := rfl

private lemma sylowElem_apply_scaledPartEquiv [Fact p.Prime]
    (x : sylowBlockSubgroup p k) {y : ℕ}
    (ι : Fin (k - y) ≃ ↥(Finset.univ \ cycleIndices p k x))
    (α : Fin y ≃ ↥(cycleIndices p k x))
    (c : Fin y → ZMod p) (hc : ∀ u, c u ≠ 0)
    (hc_eq : ∀ u, c u = ((sylowBlockMulEquiv p k).symm x (α u).1).toAdd)
    (z : Fin (p * (k - y)) ⊕ (Fin y × ZMod p)) :
    (x : Equiv.Perm (Fin (p * k)))
      (scaledPartEquiv p k y (cycleIndices p k x) c hc ι α z) =
      scaledPartEquiv p k y (cycleIndices p k x) c hc ι α (stdBlockShiftPerm p y (k - y) z) := by
  rcases z with a | ⟨u, w⟩
  · rw [stdBlockShiftPerm_inl, scaledPartEquiv_inl]
    exact (coe_apply_eq_self_iff p k x _ _).mpr (Finset.mem_sdiff.mp (ι _).2).2
  · rw [stdBlockShiftPerm_inr, scaledPartEquiv_inr, scaledPartEquiv_inr,
      ← blockShiftHom_sylowBlockMulEquiv_symm p k x,
      blockShiftHom_apply_blockEquiv, (finZModEquiv p).apply_symm_apply]
    refine congrArg (fun z ↦ blockEquiv p k ((α u).1, (finZModEquiv p).symm z)) ?_
    rw [← hc_eq u]
    ring

private noncomputable def cycleIndexEquiv [NeZero p] (x : sylowBlockSubgroup p k) :
    Fin (cycleSupportCount p k x) ≃ ↥(cycleIndices p k x) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

private noncomputable def fixedIndexEquiv [NeZero p] (x : sylowBlockSubgroup p k) :
    Fin (k - cycleSupportCount p k x) ≃ ↥(Finset.univ \ cycleIndices p k x) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, cycleSupportCount_def])).symm

private noncomputable def leftPartEquiv [hp : Fact p.Prime]
    (x : sylowBlockSubgroup p k) {y : ℕ} (hy : cycleSupportCount p k x = y) :
    Fin (p * (k - y)) ⊕ (Fin y × ZMod p) ≃ Fin (p * k) :=
  let c : Fin y → ZMod p := fun u ↦
    ((sylowBlockMulEquiv p k).symm x (cycleIndexEquiv p k x (Fin.cast hy.symm u)).1).toAdd
  have hc : ∀ u, c u ≠ 0 := fun u h0 ↦
    ((mem_cycleIndices_iff p k x _).mp (cycleIndexEquiv p k x (Fin.cast hy.symm u)).2)
      (Multiplicative.toAdd.injective h0)
  let ι : Fin (k - y) ≃ ↥(Finset.univ \ cycleIndices p k x) :=
    (finCongr (by rw [hy])).trans (fixedIndexEquiv p k x)
  let α : Fin y ≃ ↥(cycleIndices p k x) := (finCongr hy.symm).trans (cycleIndexEquiv p k x)
  scaledPartEquiv p k y (cycleIndices p k x) c hc ι α

private lemma sylowElem_apply_leftPartEquiv [hp : Fact p.Prime]
    (x : sylowBlockSubgroup p k) {y : ℕ} (hy : cycleSupportCount p k x = y)
    (z : Fin (p * (k - y)) ⊕ (Fin y × ZMod p)) :
    (x : Equiv.Perm (Fin (p * k))) (leftPartEquiv p k x hy z) =
      leftPartEquiv p k x hy (stdBlockShiftPerm p y (k - y) z) :=
  let ι : Fin (k - y) ≃ ↥(Finset.univ \ cycleIndices p k x) :=
    (finCongr (by rw [hy])).trans (fixedIndexEquiv p k x)
  let α : Fin y ≃ ↥(cycleIndices p k x) := (finCongr hy.symm).trans (cycleIndexEquiv p k x)
  let c : Fin y → ZMod p := fun u ↦ ((sylowBlockMulEquiv p k).symm x (α u).1).toAdd
  have hc : ∀ u, c u ≠ 0 := fun u h0 ↦
    ((mem_cycleIndices_iff p k x (α u).1).mp (α u).2) (Multiplicative.toAdd.injective h0)
  sylowElem_apply_scaledPartEquiv p k x ι α c hc (fun _ ↦ rfl) z

private noncomputable def fixedByPermCongr [hp : Fact p.Prime]
    (h g : sylowBlockSubgroup p k)
    (hne : (MulAction.fixedBy (Equiv.Perm (Fin (p * k))) (h, g)).Nonempty) :
    Equiv.Perm (Fin (p * (k - cycleSupportCount p k g)) ⊕
        (Fin (cycleSupportCount p k g) × ZMod p)) ≃
      Equiv.Perm (Fin (p * k)) :=
  let y := cycleSupportCount p k g
  let hy : cycleSupportCount p k h = y := (cycleSupportCount_eq_of_nonempty_fixedBy p k hne).symm
  let PG := leftPartEquiv p k g rfl
  let PH := leftPartEquiv p k h hy
  { toFun := fun τ' ↦
      { toFun := fun x ↦ PH (τ' (PG.symm x))
        invFun := fun x ↦ PG (τ'⁻¹ (PH.symm x))
        left_inv := fun x ↦ by simp
        right_inv := fun x ↦ by simp }
    invFun := fun τ ↦
      { toFun := fun x ↦ PH.symm (τ (PG x))
        invFun := fun x ↦ PG.symm (τ⁻¹ (PH x))
        left_inv := fun x ↦ by simp
        right_inv := fun x ↦ by simp }
    left_inv := fun τ' ↦ by ext x; simp
    right_inv := fun τ ↦ by ext x; simp }

private lemma fixedByPermCongr_apply [hp : Fact p.Prime]
    (h g : sylowBlockSubgroup p k)
    (hne : (MulAction.fixedBy (Equiv.Perm (Fin (p * k))) (h, g)).Nonempty)
    (τ' : Equiv.Perm (Fin (p * (k - cycleSupportCount p k g)) ⊕
      (Fin (cycleSupportCount p k g) × ZMod p)))
    (x : Fin (p * k)) :
    fixedByPermCongr p k h g hne τ' x =
      leftPartEquiv p k h (cycleSupportCount_eq_of_nonempty_fixedBy p k hne).symm
        (τ' ((leftPartEquiv p k g rfl).symm x)) := rfl

private lemma mem_fixedBy_iff_comm_stdBlockShiftPerm [hp : Fact p.Prime]
    (h g : sylowBlockSubgroup p k)
    (hne : (MulAction.fixedBy (Equiv.Perm (Fin (p * k))) (h, g)).Nonempty)
    (τ' : Equiv.Perm (Fin (p * (k - cycleSupportCount p k g)) ⊕
      (Fin (cycleSupportCount p k g) × ZMod p))) :
    fixedByPermCongr p k h g hne τ' ∈ MulAction.fixedBy (Equiv.Perm (Fin (p * k))) (h, g) ↔
      stdBlockShiftPerm p (cycleSupportCount p k g) (k - cycleSupportCount p k g) * τ' =
        τ' * stdBlockShiftPerm p (cycleSupportCount p k g) (k - cycleSupportCount p k g) := by
  have hy : cycleSupportCount p k h = cycleSupportCount p k g :=
    (cycleSupportCount_eq_of_nonempty_fixedBy p k hne).symm
  let PG := leftPartEquiv p k g rfl
  let PH := leftPartEquiv p k h hy
  rw [MulAction.mem_fixedBy, doubleCosetAction_smul, mul_inv_eq_iff_eq_mul]
  constructor
  · intro hcomm
    ext z
    have hz := Equiv.congr_fun hcomm (PG z)
    simp only [Equiv.Perm.mul_apply, fixedByPermCongr_apply] at hz
    change (h : Equiv.Perm (Fin (p * k))) (PH (τ' (PG.symm (PG z)))) =
      PH (τ' (PG.symm ((g : Equiv.Perm (Fin (p * k))) (PG z)))) at hz
    rw [PG.symm_apply_apply, sylowElem_apply_leftPartEquiv p k g rfl z, PG.symm_apply_apply,
      sylowElem_apply_leftPartEquiv p k h hy (τ' z)] at hz
    exact PH.injective hz
  · intro hcomm
    refine Equiv.ext fun x ↦ ?_
    obtain ⟨z, rfl⟩ := PG.surjective x
    have hz := Equiv.congr_fun hcomm z
    simp only [Equiv.Perm.mul_apply, fixedByPermCongr_apply]
    change (h : Equiv.Perm (Fin (p * k))) (PH (τ' (PG.symm (PG z)))) =
      PH (τ' (PG.symm ((g : Equiv.Perm (Fin (p * k))) (PG z))))
    rw [PG.symm_apply_apply, sylowElem_apply_leftPartEquiv p k g rfl z, PG.symm_apply_apply,
      sylowElem_apply_leftPartEquiv p k h hy (τ' z)]
    exact congrArg PH hz

private lemma one_ne_zero_zmod_of_prime [hp : Fact p.Prime] : (1 : ZMod p) ≠ 0 := by
  intro h1
  have hd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by simp [h1])
  exact hp.out.not_dvd_one hd

private lemma stdBlockShiftPerm_pow_inr {y m : ℕ} (n : ℕ) (u : Fin y) (w : ZMod p) :
    (stdBlockShiftPerm p y m ^ n) (.inr (u, w)) = .inr (u, w + (n : ZMod p)) := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp only [stdBlockShiftPerm, Equiv.coe_fn_mk, Sum.elim_inr, Nat.cast_add, Nat.cast_one]
    congr 1; ext <;> [rfl; ring]

private lemma commute_stdBlockShiftPerm_iff_parts [hp : Fact p.Prime] {y m : ℕ}
    (τ' : Equiv.Perm (Fin (p * m) ⊕ (Fin y × ZMod p))) :
    stdBlockShiftPerm p y m * τ' = τ' * stdBlockShiftPerm p y m ↔
      ∃ (ρ : Equiv.Perm (Fin (p * m))) (γ : Equiv.Perm (Fin y)) (d : Fin y → Fin p),
        (∀ a, τ' (.inl a) = .inl (ρ a)) ∧
        (∀ u z, τ' (.inr (u, z)) = .inr (γ u, finZModEquiv p (d u) + z)) := by
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero_zmod_of_prime p
  constructor
  · intro hcomm
    have hstep (x) : stdBlockShiftPerm p y m (τ' x) = τ' (stdBlockShiftPerm p y m x) :=
      Equiv.congr_fun hcomm x
    have hstep_inv (x) : stdBlockShiftPerm p y m (τ'⁻¹ x) = τ'⁻¹ (stdBlockShiftPerm p y m x) := by
      have h := congrArg (fun u ↦ τ'⁻¹ u) (hstep (τ'⁻¹ x))
      have h1 : τ' (τ'⁻¹ x) = x := τ'.apply_symm_apply x
      have h2 : τ'⁻¹ (τ' (stdBlockShiftPerm p y m (τ'⁻¹ x))) =
          stdBlockShiftPerm p y m (τ'⁻¹ x) := τ'.symm_apply_apply _
      rw [h1] at h
      rw [h2] at h
      exact h.symm
    have hcomm_pow (n : ℕ) :
        stdBlockShiftPerm p y m ^ n * τ' = τ' * stdBlockShiftPerm p y m ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        calc stdBlockShiftPerm p y m ^ (n + 1) * τ'
            = stdBlockShiftPerm p y m ^ n * (stdBlockShiftPerm p y m * τ') := by
              rw [pow_succ, mul_assoc]
          _ = stdBlockShiftPerm p y m ^ n * τ' * stdBlockShiftPerm p y m := by
              rw [hcomm, ← mul_assoc]
          _ = τ' * (stdBlockShiftPerm p y m ^ n * stdBlockShiftPerm p y m) := by
              rw [ih, mul_assoc]
          _ = τ' * stdBlockShiftPerm p y m ^ (n + 1) := by rw [← pow_succ]
    have hfix_inl (f : Equiv.Perm (Fin (p * m) ⊕ (Fin y × ZMod p)))
        (hf : ∀ x, stdBlockShiftPerm p y m (f x) = f (stdBlockShiftPerm p y m x))
        (a : Fin (p * m)) : ∃ b : Fin (p * m), f (.inl a) = .inl b := by
      rcases hfx : f (.inl a) with b | ⟨u, z⟩
      · exact ⟨b, rfl⟩
      · have hs := hf (.inl a)
        simp only [stdBlockShiftPerm, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hfx] at hs
        have hz : z + 1 = z := congrArg Prod.snd (Sum.inr.inj hs)
        exact False.elim (h10 (by simp at hz))
    have h_inl (a : Fin (p * m)) : ∃ b : Fin (p * m), τ' (.inl a) = .inl b :=
      hfix_inl τ' hstep a
    have h_inl_inv (b : Fin (p * m)) : ∃ a : Fin (p * m), τ'⁻¹ (.inl b) = .inl a :=
      hfix_inl τ'⁻¹ hstep_inv b
    have h_inr (f : Equiv.Perm (Fin (p * m) ⊕ (Fin y × ZMod p)))
        (hf : ∀ b : Fin (p * m), ∃ a : Fin (p * m), f⁻¹ (.inl b) = .inl a)
        (u : Fin y) (z : ZMod p) : ∃ pr : Fin y × ZMod p, f (.inr (u, z)) = .inr pr := by
      rcases hfx : f (.inr (u, z)) with b | pr
      · obtain ⟨a, ha⟩ := hf b
        have hinj : (.inr (u, z) : Fin (p * m) ⊕ (Fin y × ZMod p)) = .inl a := by
          calc (.inr (u, z) : Fin (p * m) ⊕ (Fin y × ZMod p))
              = f⁻¹ (f (.inr (u, z))) := (Equiv.symm_apply_apply f _).symm
            _ = f⁻¹ (.inl b) := by rw [hfx]
            _ = .inl a := ha
        cases hinj
      · exact ⟨pr, rfl⟩
    have h_inr_fwd := h_inr τ' h_inl_inv
    have h_inr_inv := h_inr τ'⁻¹ (by simpa using h_inl)
    let ρ : Equiv.Perm (Fin (p * m)) :=
      { toFun := fun a ↦ (h_inl a).choose
        invFun := fun b ↦ (h_inl_inv b).choose
        left_inv := fun a ↦ by
          apply Sum.inl.inj
          rw [← (h_inl_inv (h_inl a).choose).choose_spec, ← (h_inl a).choose_spec]
          exact Equiv.symm_apply_apply τ' (.inl a)
        right_inv := fun b ↦ by
          apply Sum.inl.inj
          rw [← (h_inl (h_inl_inv b).choose).choose_spec, ← (h_inl_inv b).choose_spec]
          exact Equiv.apply_symm_apply τ' (.inl b) }
    have hρ (a : Fin (p * m)) : τ' (.inl a) = .inl (ρ a) := (h_inl a).choose_spec
    let γ : Equiv.Perm (Fin y) :=
      { toFun := fun u ↦ (h_inr_fwd u 0).choose.1
        invFun := fun v ↦ (h_inr_inv v 0).choose.1
        left_inv := fun u ↦ by
          let pr := (h_inr_fwd u 0).choose
          have hpr : τ' (.inr (u, 0)) = .inr pr := (h_inr_fwd u 0).choose_spec
          let qr := (h_inr_inv pr.1 0).choose
          have hqr : τ'⁻¹ (.inr (pr.1, 0)) = .inr qr := (h_inr_inv pr.1 0).choose_spec
          have hr : (stdBlockShiftPerm p y m ^ pr.2.val) (.inr (pr.1, 0)) = .inr pr := by
            rw [stdBlockShiftPerm_pow_inr, zero_add, ZMod.natCast_zmod_val]
          have hinv_p : τ'⁻¹ (.inr pr) =
              (stdBlockShiftPerm p y m ^ pr.2.val) (τ'⁻¹ (.inr (pr.1, 0))) := by
            have hcpow : stdBlockShiftPerm p y m ^ pr.2.val * τ'⁻¹ =
                τ'⁻¹ * stdBlockShiftPerm p y m ^ pr.2.val := by
              have hc := hcomm_pow pr.2.val
              have h1 := congrArg (fun x ↦ τ'⁻¹ * x * τ'⁻¹) hc
              simpa [mul_assoc] using h1.symm
            have := Equiv.congr_fun hcpow (.inr (pr.1, 0))
            simpa [Equiv.Perm.mul_apply, hr] using this.symm
          rw [hqr, stdBlockShiftPerm_pow_inr] at hinv_p
          have hinv_self : τ'⁻¹ (τ' (.inr (u, 0))) = .inr (u, 0) :=
            τ'.symm_apply_apply (.inr (u, 0))
          have hself : (.inr (u, 0) : Fin (p * m) ⊕ (Fin y × ZMod p)) =
              .inr (qr.1, qr.2 + (pr.2.val : ZMod p)) := by
            calc (.inr (u, 0) : Fin (p * m) ⊕ (Fin y × ZMod p))
                = τ'⁻¹ (τ' (.inr (u, 0))) := hinv_self.symm
              _ = τ'⁻¹ (.inr pr) := by rw [hpr]
              _ = .inr (qr.1, qr.2 + (pr.2.val : ZMod p)) := hinv_p
          exact (congrArg Prod.fst (Sum.inr.inj hself)).symm
        right_inv := fun v ↦ by
          let pr := (h_inr_inv v 0).choose
          have hpr : τ'⁻¹ (.inr (v, 0)) = .inr pr := (h_inr_inv v 0).choose_spec
          have hr : (stdBlockShiftPerm p y m ^ pr.2.val) (.inr (pr.1, 0)) = .inr pr := by
            rw [stdBlockShiftPerm_pow_inr, zero_add, ZMod.natCast_zmod_val]
          have hfwd_p : τ' (.inr pr) =
              (stdBlockShiftPerm p y m ^ pr.2.val) (τ' (.inr (pr.1, 0))) := by
            have := Equiv.congr_fun (hcomm_pow pr.2.val) (.inr (pr.1, 0))
            simpa [Equiv.Perm.mul_apply, hr] using this.symm
          rw [(h_inr_fwd pr.1 0).choose_spec, stdBlockShiftPerm_pow_inr] at hfwd_p
          have happly_inv : τ' (τ'⁻¹ (.inr (v, 0))) = .inr (v, 0) :=
            τ'.apply_symm_apply (.inr (v, 0))
          have hself : (.inr (v, 0) : Fin (p * m) ⊕ (Fin y × ZMod p)) =
              .inr ((h_inr_fwd pr.1 0).choose.1,
                (h_inr_fwd pr.1 0).choose.2 + (pr.2.val : ZMod p)) := by
            calc (.inr (v, 0) : Fin (p * m) ⊕ (Fin y × ZMod p))
                = τ' (τ'⁻¹ (.inr (v, 0))) := happly_inv.symm
              _ = τ' (.inr pr) := by rw [hpr]
              _ = .inr ((h_inr_fwd pr.1 0).choose.1,
                    (h_inr_fwd pr.1 0).choose.2 + (pr.2.val : ZMod p)) := hfwd_p
          exact (congrArg Prod.fst (Sum.inr.inj hself)).symm }
    let d : Fin y → Fin p := fun u ↦ (finZModEquiv p).symm (h_inr_fwd u 0).choose.2
    refine ⟨ρ, γ, d, hρ, fun u z ↦ ?_⟩
    have hzpow : (stdBlockShiftPerm p y m ^ z.val) (.inr (u, 0)) = .inr (u, z) := by
      rw [stdBlockShiftPerm_pow_inr, zero_add, ZMod.natCast_zmod_val]
    have hτ := Equiv.congr_fun (hcomm_pow z.val) (.inr (u, 0))
    change (stdBlockShiftPerm p y m ^ z.val) (τ' (.inr (u, 0))) =
      τ' ((stdBlockShiftPerm p y m ^ z.val) (.inr (u, 0))) at hτ
    rw [hzpow, (h_inr_fwd u 0).choose_spec, stdBlockShiftPerm_pow_inr,
      ZMod.natCast_zmod_val] at hτ
    rw [← hτ]
    simp only [d, γ, (finZModEquiv p).apply_symm_apply]
    rfl
  · rintro ⟨ρ, γ, d, h1, h2⟩
    ext x
    rcases x with a | ⟨u, z⟩
    · simp only [Equiv.Perm.mul_apply]
      have ha : stdBlockShiftPerm p y m (.inl a) = .inl a := rfl
      have hρa : stdBlockShiftPerm p y m (.inl (ρ a)) = .inl (ρ a) := rfl
      rw [h1 a, hρa, ha, h1 a]
    · simp only [Equiv.Perm.mul_apply]
      have hs1 : stdBlockShiftPerm p y m (τ' (.inr (u, z))) =
          .inr (γ u, finZModEquiv p (d u) + z + 1) := by
        rw [h2]
        rfl
      have hs2 : τ' (stdBlockShiftPerm p y m (.inr (u, z))) =
          .inr (γ u, finZModEquiv p (d u) + (z + 1)) := by
        change τ' (.inr (u, z + 1)) = _
        rw [h2]
      rw [hs1, hs2, add_assoc]

private def shiftPermOfParts [NeZero p] {y m : ℕ}
    (q : Equiv.Perm (Fin (p * m)) × Equiv.Perm (Fin y) × (Fin y → Fin p)) :
    Equiv.Perm (Fin (p * m) ⊕ (Fin y × ZMod p)) where
  toFun := Sum.elim (fun a ↦ .inl (q.1 a))
    (fun puz ↦ .inr (q.2.1 puz.1, finZModEquiv p (q.2.2 puz.1) + puz.2))
  invFun := Sum.elim (fun b ↦ .inl (q.1⁻¹ b))
    (fun pvw ↦ .inr (q.2.1⁻¹ pvw.1, pvw.2 - finZModEquiv p (q.2.2 (q.2.1⁻¹ pvw.1))))
  left_inv x := by
    rcases x with a | ⟨u, z⟩
    · simp
    · simp [add_sub_cancel_left]
  right_inv x := by
    rcases x with b | ⟨v, w⟩
    · simp
    · simp [add_sub_cancel]

private lemma shiftPermOfParts_inl [NeZero p] {y m : ℕ}
    (q : Equiv.Perm (Fin (p * m)) × Equiv.Perm (Fin y) × (Fin y → Fin p)) (a : Fin (p * m)) :
    shiftPermOfParts p q (.inl a) = .inl (q.1 a) := rfl

private lemma shiftPermOfParts_inr [NeZero p] {y m : ℕ}
    (q : Equiv.Perm (Fin (p * m)) × Equiv.Perm (Fin y) × (Fin y → Fin p))
    (u : Fin y) (z : ZMod p) :
    shiftPermOfParts p q (.inr (u, z)) =
      .inr (q.2.1 u, finZModEquiv p (q.2.2 u) + z) := rfl

private lemma shiftPermOfParts_comm [hp : Fact p.Prime] {y m : ℕ}
    (q : Equiv.Perm (Fin (p * m)) × Equiv.Perm (Fin y) × (Fin y → Fin p)) :
    stdBlockShiftPerm p y m * shiftPermOfParts p q =
      shiftPermOfParts p q * stdBlockShiftPerm p y m :=
  (commute_stdBlockShiftPerm_iff_parts p (shiftPermOfParts p q)).mpr
    ⟨q.1, q.2.1, q.2.2, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

private lemma shiftPermOfParts_injective [NeZero p] {y m : ℕ} :
    Function.Injective (shiftPermOfParts p (y := y) (m := m)) := by
  rintro ⟨ρ₁, γ₁, d₁⟩ ⟨ρ₂, γ₂, d₂⟩ h
  have hρ : ρ₁ = ρ₂ := by
    ext a
    exact congrArg Fin.val (Sum.inl.inj (Equiv.congr_fun h (.inl a)))
  have hγ : γ₁ = γ₂ := by
    ext u
    exact congrArg Fin.val (congrArg Prod.fst (Sum.inr.inj (Equiv.congr_fun h (.inr (u, 0)))))
  have hd : d₁ = d₂ := by
    ext u
    have h1 := congrArg Prod.snd (Sum.inr.inj (Equiv.congr_fun h (.inr (u, 0))))
    simp only [add_zero] at h1
    exact congrArg Fin.val ((finZModEquiv p).injective h1)
  exact Prod.ext hρ (Prod.ext hγ hd)

private noncomputable def shiftPartsOfComm [hp : Fact p.Prime] {y m : ℕ}
    (τ' : Equiv.Perm (Fin (p * m) ⊕ (Fin y × ZMod p)))
    (hcomm : stdBlockShiftPerm p y m * τ' = τ' * stdBlockShiftPerm p y m) :
    { q : Equiv.Perm (Fin (p * m)) × Equiv.Perm (Fin y) × (Fin y → Fin p) //
      shiftPermOfParts p q = τ' } :=
  let hex := (commute_stdBlockShiftPerm_iff_parts p τ').mp hcomm
  let ρ := hex.choose
  let γ := hex.choose_spec.choose
  let d := hex.choose_spec.choose_spec.choose
  let hspec := hex.choose_spec.choose_spec.choose_spec
  ⟨(ρ, γ, d), by
    ext x
    rcases x with a | ⟨u, z⟩
    · exact (hspec.1 a).symm
    · exact (hspec.2 u z).symm⟩

/-- Explicit product decomposition of the Burnside fixed-point set `S_{pk}^{h, g}` when nonempty:
`S_{pk}^{h, g} ≃ Perm (Fin (p * (k - y))) × Perm (Fin y) × (Fin y → Fin p)`, where `y = R(g)` is
the common number of `p`-cycles of `g` and `h`. -/
noncomputable def fixedByEquiv [hp : Fact p.Prime]
    (h g : sylowBlockSubgroup p k)
    (hne : (MulAction.fixedBy (Equiv.Perm (Fin (p * k))) (h, g)).Nonempty) :
    MulAction.fixedBy (Equiv.Perm (Fin (p * k))) (h, g) ≃
      Equiv.Perm (Fin (p * (k - cycleSupportCount p k g))) ×
        Equiv.Perm (Fin (cycleSupportCount p k g)) ×
        (Fin (cycleSupportCount p k g) → Fin p) where
  toFun τ :=
    let τ' := (fixedByPermCongr p k h g hne).symm τ.1
    have hcomm : stdBlockShiftPerm p (cycleSupportCount p k g)
        (k - cycleSupportCount p k g) * τ' =
        τ' * stdBlockShiftPerm p (cycleSupportCount p k g)
          (k - cycleSupportCount p k g) := by
      have hτ := τ.2
      rw [← (fixedByPermCongr p k h g hne).apply_symm_apply τ.1] at hτ
      exact (mem_fixedBy_iff_comm_stdBlockShiftPerm p k h g hne _).mp hτ
    (shiftPartsOfComm p τ' hcomm).1
  invFun q :=
    ⟨fixedByPermCongr p k h g hne (shiftPermOfParts p q),
      (mem_fixedBy_iff_comm_stdBlockShiftPerm p k h g hne (shiftPermOfParts p q)).mpr
        (shiftPermOfParts_comm p q)⟩
  left_inv τ := by
    apply Subtype.ext
    dsimp only
    rw [(shiftPartsOfComm p _ _).2]
    exact (fixedByPermCongr p k h g hne).apply_symm_apply τ.1
  right_inv q := by
    dsimp only
    apply shiftPermOfParts_injective p
    rw [(shiftPartsOfComm p _ _).2]
    exact (fixedByPermCongr p k h g hne).symm_apply_apply (shiftPermOfParts p q)

private lemma fixedByEquiv_symm_apply_coe [hp : Fact p.Prime]
    (h g : sylowBlockSubgroup p k)
    (hne : (MulAction.fixedBy (Equiv.Perm (Fin (p * k))) (h, g)).Nonempty)
    (q : Equiv.Perm (Fin (p * (k - cycleSupportCount p k g))) ×
      Equiv.Perm (Fin (cycleSupportCount p k g)) ×
      (Fin (cycleSupportCount p k g) → Fin p)) :
    ((fixedByEquiv p k h g hne).symm q : Equiv.Perm (Fin (p * k))) =
      fixedByPermCongr p k h g hne (shiftPermOfParts p q) := rfl

/-- Cardinality of the Burnside fixed-point set `S_{pk}^{h, g}` when nonempty:
`|S_{pk}^{h, g}| = ((k - y) * p)! * y! * p ^ y`, where `y = R(g)`. -/
theorem card_fixedBy_sylowBlockSubgroup [hp : Fact p.Prime]
    (h g : sylowBlockSubgroup p k)
    (hne : (MulAction.fixedBy (Equiv.Perm (Fin (p * k))) (h, g)).Nonempty) :
    Fintype.card (MulAction.fixedBy (Equiv.Perm (Fin (p * k))) (h, g)) =
      Nat.factorial (p * (k - cycleSupportCount p k g)) *
        Nat.factorial (cycleSupportCount p k g) *
        p ^ cycleSupportCount p k g := by
  classical
  rw [Fintype.card_congr (fixedByEquiv p k h g hne), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, ← mul_assoc]

/-- Log-size additivity along `fixedByEquiv`: for any `τ ∈ S_{pk}^{h, g}` mapped to
`(ρ, γ, d)` under `fixedByEquiv p k h g hne`, `T(τ) = y + T_{k - y}(ρ)` where `y = R(g)`. -/
theorem doubleCosetSizeLog_fixedByEquiv [hp : Fact p.Prime]
    (h g : sylowBlockSubgroup p k)
    (hne : (MulAction.fixedBy (Equiv.Perm (Fin (p * k))) (h, g)).Nonempty)
    (τ : MulAction.fixedBy (Equiv.Perm (Fin (p * k))) (h, g)) :
    doubleCosetSizeLog p k τ.1 = cycleSupportCount p k g +
      doubleCosetSizeLog p (k - cycleSupportCount p k g) (fixedByEquiv p k h g hne τ).1 := by
  set y := cycleSupportCount p k g
  have hy : cycleSupportCount p k h = y := (cycleSupportCount_eq_of_nonempty_fixedBy p k hne).symm
  obtain ⟨⟨ρ, γ, d⟩, hτeq⟩ : ∃ q, τ = (fixedByEquiv p k h g hne).symm q :=
    ⟨fixedByEquiv p k h g hne τ, ((fixedByEquiv p k h g hne).symm_apply_apply τ).symm⟩
  subst hτeq
  simp only [(fixedByEquiv p k h g hne).apply_symm_apply]
  let τ' : Equiv.Perm (Fin (p * (k - y)) ⊕ (Fin y × ZMod p)) := shiftPermOfParts p (ρ, γ, d)
  let τ₀ : Equiv.Perm (Fin (p * k)) := fixedByPermCongr p k h g hne τ'
  rw [fixedByEquiv_symm_apply_coe p k h g hne (ρ, γ, d)]
  change doubleCosetSizeLog p k τ₀ = y + doubleCosetSizeLog p (k - y) ρ
  let PG := leftPartEquiv p k g rfl
  let PH := leftPartEquiv p k h hy
  let ιg : Fin (k - y) ≃ ↥(Finset.univ \ cycleIndices p k g) :=
    (finCongr (by rfl)).trans (fixedIndexEquiv p k g)
  let ιh : Fin (k - y) ≃ ↥(Finset.univ \ cycleIndices p k h) :=
    (finCongr (by rw [hy])).trans (fixedIndexEquiv p k h)
  let αg : Fin y ≃ ↥(cycleIndices p k g) := (finCongr rfl).trans (cycleIndexEquiv p k g)
  let αh : Fin y ≃ ↥(cycleIndices p k h) := (finCongr hy.symm).trans (cycleIndexEquiv p k h)
  let cg : Fin y → ZMod p := fun u ↦
    ((sylowBlockMulEquiv p k).symm g (cycleIndexEquiv p k g (Fin.cast rfl u)).1).toAdd
  let ch : Fin y → ZMod p := fun v ↦
    ((sylowBlockMulEquiv p k).symm h (cycleIndexEquiv p k h (Fin.cast hy.symm v)).1).toAdd
  have hcg : ∀ u, cg u ≠ 0 := fun u h0 ↦
    ((mem_cycleIndices_iff p k g _).mp (cycleIndexEquiv p k g (Fin.cast rfl u)).2)
      (Multiplicative.toAdd.injective h0)
  have hch : ∀ v, ch v ≠ 0 := fun v h0 ↦
    ((mem_cycleIndices_iff p k h _).mp (cycleIndexEquiv p k h (Fin.cast hy.symm v)).2)
      (Multiplicative.toAdd.injective h0)
  have hPG_inl (a : Fin (k - y)) (i : Fin p) :
      PG (.inl (blockEquiv p (k - y) (a, i))) = blockEquiv p k ((ιg a).1, i) := by
    change scaledPartEquiv p k y (cycleIndices p k g) cg hcg ιg αg
      (.inl (blockEquiv p (k - y) (a, i))) = blockEquiv p k ((ιg a).1, i)
    rw [scaledPartEquiv_inl]
    simp [ιg]
  have hPH_inl (x : Fin (p * (k - y))) :
      PH (.inl x) = blockEquiv p k ((ιh ((blockEquiv p (k - y)).symm x).1).1,
        ((blockEquiv p (k - y)).symm x).2) :=
    scaledPartEquiv_inl p k y (cycleIndices p k h) ch hch ιh αh x
  have hPH_inl_pair (a' : Fin (k - y)) (i' : Fin p) :
      PH (.inl (blockEquiv p (k - y) (a', i'))) = blockEquiv p k ((ιh a').1, i') := by
    rw [hPH_inl, (blockEquiv p (k - y)).symm_apply_apply]
  have hPG_inr (u : Fin y) (z : ZMod p) :
      PG (.inr (u, z)) = blockEquiv p k ((αg u).1, (finZModEquiv p).symm (cg u * z)) :=
    scaledPartEquiv_inr p k y (cycleIndices p k g) cg hcg ιg αg u z
  have hPH_inr (v : Fin y) (w : ZMod p) :
      PH (.inr (v, w)) = blockEquiv p k ((αh v).1, (finZModEquiv p).symm (ch v * w)) :=
    scaledPartEquiv_inr p k y (cycleIndices p k h) ch hch ιh αh v w
  have hτ₀_apply (z : Fin (p * (k - y)) ⊕ (Fin y × ZMod p)) : τ₀ (PG z) = PH (τ' z) := by
    change PH (τ' (PG.symm (PG z))) = PH (τ' z)
    rw [PG.symm_apply_apply]
  have hinr_mem (u : Fin y) : (αg u).1 ∈ blockConjSet p k τ₀ := by
    rw [blockCycle_conj_iff]
    refine ⟨(αh (γ u)).1, ch (γ u) * (cg u)⁻¹, ch (γ u) * finZModEquiv p (d u),
      mul_ne_zero (hch (γ u)) (inv_ne_zero (hcg u)), fun i ↦ ?_⟩
    have hpi : blockEquiv p k ((αg u).1, i) = PG (.inr (u, (cg u)⁻¹ * finZModEquiv p i)) := by
      rw [hPG_inr, ← mul_assoc, mul_inv_cancel₀ (hcg u), one_mul,
        (finZModEquiv p).symm_apply_apply]
    rw [hpi, hτ₀_apply]
    change PH (shiftPermOfParts p (ρ, γ, d) (.inr (u, (cg u)⁻¹ * finZModEquiv p i))) = _
    rw [shiftPermOfParts_inr, hPH_inr]
    refine congrArg (fun z ↦ blockEquiv p k ((αh (γ u)).1, (finZModEquiv p).symm z)) ?_
    ring
  have hinl_mem (a : Fin (k - y)) :
      (ιg a).1 ∈ blockConjSet p k τ₀ ↔ a ∈ blockConjSet p (k - y) ρ := by
    rw [blockCycle_conj_iff, blockCycle_conj_iff]
    constructor
    · rintro ⟨j', c, s, hc, hmap⟩
      let pr0 := (blockEquiv p (k - y)).symm (ρ (blockEquiv p (k - y) (a, (0 : Fin p))))
      let a' := pr0.1
      have h0 : PH (.inl (ρ (blockEquiv p (k - y) (a, (0 : Fin p))))) =
          blockEquiv p k ((ιh a').1, pr0.2) := by
        rw [hPH_inl]
      have hj' : j' = (ιh a').1 := by
        have hm0 := hmap 0
        rw [← hPG_inl, hτ₀_apply] at hm0
        change PH (shiftPermOfParts p (ρ, γ, d) (.inl (blockEquiv p (k - y) (a, 0)))) = _ at hm0
        rw [shiftPermOfParts_inl, h0] at hm0
        exact (congrArg Prod.fst ((blockEquiv p k).injective hm0)).symm
      refine ⟨a', c, s, hc, fun i ↦ ?_⟩
      have hmi := hmap i
      rw [← hPG_inl, hτ₀_apply] at hmi
      change PH (shiftPermOfParts p (ρ, γ, d) (.inl (blockEquiv p (k - y) (a, i)))) = _ at hmi
      rw [shiftPermOfParts_inl, hj', ← hPH_inl_pair] at hmi
      exact Sum.inl.inj (PH.injective hmi)
    · rintro ⟨a', c, s, hc, hmap⟩
      refine ⟨(ιh a').1, c, s, hc, fun i ↦ ?_⟩
      rw [← hPG_inl, hτ₀_apply]
      change PH (shiftPermOfParts p (ρ, γ, d) (.inl (blockEquiv p (k - y) (a, i)))) = _
      rw [shiftPermOfParts_inl, hmap i, hPH_inl_pair]
  have hbij : ↥(blockConjSet p k τ₀) ≃ ↥(blockConjSet p (k - y) ρ) ⊕ Fin y :=
    { toFun := fun ⟨j, hj⟩ ↦
        if hmem : j ∈ cycleIndices p k g then Sum.inr (αg.symm ⟨j, hmem⟩)
        else Sum.inl ⟨ιg.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hmem⟩⟩,
          (hinl_mem _).mp (by simpa using hj)⟩
      invFun := Sum.elim (fun ⟨a, ha⟩ ↦ ⟨(ιg a).1, (hinl_mem a).mpr ha⟩)
        (fun u ↦ ⟨(αg u).1, hinr_mem u⟩)
      left_inv := fun ⟨j, hj⟩ ↦ by
        by_cases hmem : j ∈ cycleIndices p k g
        · simp [hmem]
        · simp [hmem]
      right_inv := fun x ↦ by
        rcases x with ⟨a, ha⟩ | u
        · have hnot : (ιg a).1 ∉ cycleIndices p k g := (Finset.mem_sdiff.mp (ιg a).2).2
          simp [hnot]
        · simp [(αg u).2] }
  have hcard : (blockConjSet p k τ₀).card = (blockConjSet p (k - y) ρ).card + y := by
    classical
    rw [← Fintype.card_coe, Fintype.card_congr hbij, Fintype.card_sum, Fintype.card_coe,
      Fintype.card_fin]
  have hτle : (blockConjSet p k τ₀).card ≤ k :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
  have hρle : (blockConjSet p (k - y) ρ).card ≤ k - y :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin (k - y))
  have hyle : y ≤ k := cycleSupportCount_le p k g
  rw [doubleCosetSizeLog_def, doubleCosetSizeLog_def, hcard]
  omega

end FixedByEquiv

end Papers.arxiv_2511_01058
