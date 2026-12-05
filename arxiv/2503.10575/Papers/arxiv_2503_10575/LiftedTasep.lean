module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brune Massoulié, Clément Erignoux, Cristina
   Toninelli, Werner Krauth, "Velocity trapping in the lifted TASEP and the true self-avoiding
   random walk", arXiv:2503.10575 (v1), https://arxiv.org/abs/2503.10575v1, DOI:
   https://doi.org/10.1103/mqdr-x95j. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lifted TASEP: Configuration Space, Uniform Stationarity, and Pointer Drift

This module formalizes the lifted totally asymmetric simple exclusion process (lifted TASEP) on
`ℤ / Lℤ` with `N` hard-core particles and one active pointer, following Massoulié, Erignoux,
Toninelli, and Krauth, *Velocity trapping in the lifted TASEP and the true self-avoiding random
walk*. It constructs `LiftedTasepConfig L N` (`card_liftedTasepConfig`), cyclic navigation
`prevOcc`/`nextOcc`, the move/collide and pullback bijections `detStep`/`pullbackStep`, the doubly
stochastic transition matrix `liftedTasepMatrix` (`uniform_isStationaryMeasure_liftedTasep`), and
the stationary and coarse-grained pointer drifts (`equilibriumPointerDrift_eq`,
`equilibriumPointerDrift_crit_eq_zero`, `criticalCoarseGrainedPointerDrift`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2503_10575

open Finset Matrix ProbabilityTheory

/-- A lifted TASEP configuration on `ℤ / Lℤ` with `N` particles and an active occupied pointer. -/
structure LiftedTasepConfig (L N : ℕ) [NeZero L] where
  /-- Particle occupancy indicator on the periodic lattice `ℤ / Lℤ`. -/
  occ : ZMod L → Bool
  /-- Active pointer site on the periodic lattice `ℤ / Lℤ`. -/
  ptr : ZMod L
  /-- Total number of occupied sites equals `N`. -/
  card_occ : (Finset.univ.filter fun x ↦ occ x).card = N
  /-- The site carrying the pointer is occupied. -/
  occ_ptr : occ ptr = true

/-- Extensionality for `LiftedTasepConfig`. -/
@[ext] theorem LiftedTasepConfig.ext {L N : ℕ} [NeZero L] {c₁ c₂ : LiftedTasepConfig L N}
    (hocc : c₁.occ = c₂.occ) (hptr : c₁.ptr = c₂.ptr) : c₁ = c₂ := by
  cases c₁; cases c₂; cases hocc; cases hptr; rfl

/-- Decidable equality on `LiftedTasepConfig L N`. -/
instance instDecidableEqLiftedTasepConfig (L N : ℕ) [NeZero L] :
    DecidableEq (LiftedTasepConfig L N) := fun a b ↦
  decidable_of_iff (a.occ = b.occ ∧ a.ptr = b.ptr)
    ⟨fun ⟨h1, h2⟩ ↦ LiftedTasepConfig.ext h1 h2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Finite type structure on `LiftedTasepConfig L N`. -/
instance instFintypeLiftedTasepConfig (L N : ℕ) [NeZero L] :
    Fintype (LiftedTasepConfig L N) :=
  Fintype.ofEquiv
    {x : (ZMod L → Bool) × ZMod L //
      (Finset.univ.filter fun z ↦ x.1 z).card = N ∧ x.1 x.2 = true}
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2.1, x.2.2⟩
      invFun := fun c ↦ ⟨(c.occ, c.ptr), ⟨c.card_occ, c.occ_ptr⟩⟩
      left_inv := fun x ↦ by rcases x with ⟨⟨_, _⟩, _, _⟩; rfl
      right_inv := fun c ↦ by cases c; rfl }

private def configSigmaEquiv (L N : ℕ) [NeZero L] :
    LiftedTasepConfig L N ≃
      Σ s : Finset.powersetCard N (Finset.univ : Finset (ZMod L)), {p : ZMod L // p ∈ s.1} where
  toFun c :=
    ⟨⟨Finset.univ.filter fun x ↦ c.occ x, Finset.mem_powersetCard.mpr ⟨subset_univ _, c.card_occ⟩⟩,
      ⟨c.ptr, Finset.mem_filter.mpr ⟨mem_univ _, c.occ_ptr⟩⟩⟩
  invFun x :=
    { occ := fun z ↦ decide (z ∈ x.1.1)
      ptr := x.2.1
      card_occ := by
        have hfilt : (Finset.univ.filter fun z : ZMod L ↦ decide (z ∈ x.1.1)) = x.1.1 := by
          ext z; simp
        rw [hfilt]; exact (Finset.mem_powersetCard.mp x.1.2).2
      occ_ptr := decide_eq_true x.2.2 }
  left_inv c := LiftedTasepConfig.ext (by ext z; simp) rfl
  right_inv x := by rcases x with ⟨⟨s, hs⟩, ⟨p, hp⟩⟩; ext <;> simp

/-- Cardinality of the lifted TASEP configuration space: `N * Nat.choose L N`. -/
theorem card_liftedTasepConfig (L N : ℕ) [NeZero L] :
    Fintype.card (LiftedTasepConfig L N) = N * Nat.choose L N := by
  rw [Fintype.card_congr (configSigmaEquiv L N), Fintype.card_sigma]
  have hfiber : ∀ s : Finset.powersetCard N (Finset.univ : Finset (ZMod L)),
      Fintype.card {p : ZMod L // p ∈ s.1} = N := fun s ↦ by
    rw [Fintype.card_coe]; exact (Finset.mem_powersetCard.mp s.2).2
  simp only [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_powersetCard, ZMod.card, smul_eq_mul, mul_comm]

/-- Nonemptiness of the lifted TASEP configuration space whenever `1 ≤ N ∧ N ≤ L`. -/
theorem nonempty_liftedTasepConfig {L N : ℕ} [NeZero L] (hN1 : 1 ≤ N) (hNL : N ≤ L) :
    Nonempty (LiftedTasepConfig L N) := by
  rw [← Fintype.card_pos_iff, card_liftedTasepConfig]
  exact Nat.mul_pos (Nat.succ_le_iff.mp hN1) (Nat.choose_pos hNL)

/-- The uniform probability weight `1 / |Ω|` on lifted TASEP configurations. -/
noncomputable def uniformLiftedTasep (L N : ℕ) [NeZero L] : LiftedTasepConfig L N → ℝ :=
  fun _ ↦ 1 / (Fintype.card (LiftedTasepConfig L N) : ℝ)

/-- Definitional equality for `uniformLiftedTasep`. -/
lemma uniformLiftedTasep_def (L N : ℕ) [NeZero L] :
    uniformLiftedTasep L N = fun _ ↦ 1 / (Fintype.card (LiftedTasepConfig L N) : ℝ) := by rfl

/-- Pointwise evaluation of `uniformLiftedTasep`. -/
@[simp, grind =]
lemma uniformLiftedTasep_apply (L N : ℕ) [NeZero L] (c : LiftedTasepConfig L N) :
    uniformLiftedTasep L N c = 1 / (Fintype.card (LiftedTasepConfig L N) : ℝ) := by rfl

/-- For `1 ≤ N ∧ N ≤ L`, `uniformLiftedTasep L N` is a probability distribution. -/
theorem isProbDist_uniformLiftedTasep {L N : ℕ} [NeZero L] (hN1 : 1 ≤ N) (hNL : N ≤ L) :
    IsProbDist (uniformLiftedTasep L N) := by
  have : Nonempty (LiftedTasepConfig L N) := nonempty_liftedTasepConfig hN1 hNL
  have hcard : (Fintype.card (LiftedTasepConfig L N) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ by rw [uniformLiftedTasep_apply]; positivity, ?_⟩
  simp only [uniformLiftedTasep_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
  exact mul_inv_cancel₀ hcard

private def stepDist {L : ℕ} (s : ZMod L) (η : ZMod L → Bool) (p : ZMod L) : ℕ :=
  match Fin.find? (fun k : Fin L ↦ η (p + s * ((k.1 + 1 : ℕ) : ZMod L))) with
  | some k => k.1
  | none => L - 1

private def prevDist {L : ℕ} (η : ZMod L → Bool) (p : ZMod L) : ℕ := stepDist (-1) η p
private def nextDist {L : ℕ} (η : ZMod L → Bool) (p : ZMod L) : ℕ := stepDist 1 η p

/-- Nearest occupied site cyclically to the left of `p` on `ℤ / Lℤ` (defaulting to `p`). -/
def prevOcc {L : ℕ} (η : ZMod L → Bool) (p : ZMod L) : ZMod L :=
  p - ((prevDist η p + 1 : ℕ) : ZMod L)

/-- Nearest occupied site cyclically to the right of `p` on `ℤ / Lℤ` (defaulting to `p`). -/
def nextOcc {L : ℕ} (η : ZMod L → Bool) (p : ZMod L) : ZMod L :=
  p + ((nextDist η p + 1 : ℕ) : ZMod L)

private lemma natCast_sub_add_one {L d j : ℕ} (hj : j < d) :
    (((d - 1 - j) + 1 : ℕ) : ZMod L) + ((j + 1 : ℕ) : ZMod L) = ((d + 1 : ℕ) : ZMod L) := by
  rw [← Nat.cast_add]; congr 1; omega

private lemma exists_step_of_unit {L : ℕ} [NeZero L] {s : ZMod L} (hs : s * s = 1)
    {η : ZMod L → Bool} (p : ZMod L) (hex : ∃ y : ZMod L, η y = true) :
    ∃ k : Fin L, η (p + s * ((k.1 + 1 : ℕ) : ZMod L)) = true := by
  rcases hex with ⟨y, hy⟩
  set m := s * (y - p)
  by_cases hm0 : m = 0
  · refine ⟨⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩, ?_⟩
    have hL : ((L - 1 + 1 : ℕ) : ZMod L) = 0 := by
      rw [Nat.sub_add_cancel (NeZero.pos L), ZMod.natCast_self]
    have hyp : y = p := sub_eq_zero.mp (by
      calc y - p = s * s * (y - p) := by rw [hs, one_mul]
        _ = s * m := mul_assoc s s (y - p)
        _ = 0 := by rw [hm0, mul_zero])
    rw [hL, mul_zero, add_zero, ← hyp]; exact hy
  · have hm_pos : 0 < m.val := Nat.pos_of_ne_zero (fun h ↦ hm0 ((ZMod.val_eq_zero m).mp h))
    refine ⟨⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (ZMod.val_lt _)⟩, ?_⟩
    have hcast : ((m.val - 1 + 1 : ℕ) : ZMod L) = m := by
      rw [Nat.sub_add_cancel hm_pos, ZMod.natCast_zmod_val]
    have hsm : p + s * m = y := by
      calc p + s * m = p + s * s * (y - p) := by dsimp [m]; ring
        _ = y := by rw [hs]; ring
    rw [hcast, hsm]; exact hy

private lemma stepDist_spec_of_unit {L : ℕ} [NeZero L] {s : ZMod L} (hs : s * s = 1)
    {η : ZMod L → Bool} (p : ZMod L) (hex : ∃ y : ZMod L, η y = true) :
    stepDist s η p < L ∧ η (p + s * ((stepDist s η p + 1 : ℕ) : ZMod L)) = true ∧
      ∀ j < stepDist s η p, η (p + s * ((j + 1 : ℕ) : ZMod L)) = false := by
  have hk_ex := exists_step_of_unit hs p hex
  have hfind := Fin.find?_eq_some_find_of_exists hk_ex
  let k := Fin.find (fun k : Fin L ↦ η (p + s * ((k.1 + 1 : ℕ) : ZMod L)) = true) hk_ex
  have hdist : stepDist s η p = k.1 := by unfold stepDist; rw [hfind]
  refine ⟨hdist ▸ k.2, ?_, fun j hj ↦ ?_⟩
  · rw [hdist]; exact Fin.find_spec hk_ex
  · rw [hdist] at hj
    exact Bool.eq_false_iff.mpr
      (Fin.find_min hk_ex (show (⟨j, Nat.lt_trans hj k.2⟩ : Fin L) < k from hj))

private lemma prevDist_spec_of_exists {L : ℕ} [NeZero L] {η : ZMod L → Bool} (p : ZMod L)
    (hex : ∃ y : ZMod L, η y = true) :
    prevDist η p < L ∧ η (prevOcc η p) = true ∧
      ∀ j < prevDist η p, η (p - ((j + 1 : ℕ) : ZMod L)) = false := by
  obtain ⟨h1, h2, h3⟩ := stepDist_spec_of_unit (s := (-1 : ZMod L)) (by ring) p hex
  refine ⟨h1, ?_, fun j hj ↦ ?_⟩
  · unfold prevOcc prevDist; convert h2 using 2; ring
  · convert h3 j hj using 2; ring

private lemma nextDist_spec_of_exists {L : ℕ} [NeZero L] {η : ZMod L → Bool} (p : ZMod L)
    (hex : ∃ y : ZMod L, η y = true) :
    nextDist η p < L ∧ η (nextOcc η p) = true ∧
      ∀ j < nextDist η p, η (p + ((j + 1 : ℕ) : ZMod L)) = false := by
  obtain ⟨h1, h2, h3⟩ := stepDist_spec_of_unit (s := (1 : ZMod L)) (by ring) p hex
  refine ⟨h1, ?_, fun j hj ↦ ?_⟩
  · unfold nextOcc nextDist; convert h2 using 2; ring
  · convert h3 j hj using 2; ring

private lemma prevDist_le_of_occ {L : ℕ} [NeZero L] {η : ZMod L → Bool} (p : ZMod L)
    {j : ℕ} (_hj : j < L) (hocc : η (p - ((j + 1 : ℕ) : ZMod L)) = true) :
    prevDist η p ≤ j := by
  by_contra! hlt
  have hfalse := (prevDist_spec_of_exists p ⟨_, hocc⟩).2.2 j hlt
  rw [hocc] at hfalse; exact Bool.noConfusion hfalse

private lemma nextDist_le_of_occ {L : ℕ} [NeZero L] {η : ZMod L → Bool} (p : ZMod L)
    {j : ℕ} (_hj : j < L) (hocc : η (p + ((j + 1 : ℕ) : ZMod L)) = true) :
    nextDist η p ≤ j := by
  by_contra! hlt
  have hfalse := (nextDist_spec_of_exists p ⟨_, hocc⟩).2.2 j hlt
  rw [hocc] at hfalse; exact Bool.noConfusion hfalse

/-- When site `p` is occupied, its cyclic left neighbor `prevOcc η p` is occupied. -/
theorem eta_prevOcc {L : ℕ} [NeZero L] {η : ZMod L → Bool} {p : ZMod L} (hp : η p = true) :
    η (prevOcc η p) = true := (prevDist_spec_of_exists p ⟨p, hp⟩).2.1

/-- When site `p` is occupied, its cyclic right neighbor `nextOcc η p` is occupied. -/
theorem eta_nextOcc {L : ℕ} [NeZero L] {η : ZMod L → Bool} {p : ZMod L} (hp : η p = true) :
    η (nextOcc η p) = true := (nextDist_spec_of_exists p ⟨p, hp⟩).2.1

private lemma stepDist_neg_inv {L : ℕ} [NeZero L] {s : ZMod L} (hs : s * s = 1)
    {η : ZMod L → Bool} {p : ZMod L} (hp : η p = true) :
    stepDist (-s) η (p + s * ((stepDist s η p + 1 : ℕ) : ZMod L)) = stepDist s η p := by
  obtain ⟨_, hq, hmin⟩ := stepDist_spec_of_unit hs p ⟨p, hp⟩
  have hns : (-s) * (-s) = 1 := by linear_combination hs
  set q := p + s * ((stepDist s η p + 1 : ℕ) : ZMod L)
  have hle : stepDist (-s) η q ≤ stepDist s η p := by
    by_contra! hlt
    have hfalse := (stepDist_spec_of_unit hns q ⟨q, hq⟩).2.2 (stepDist s η p) hlt
    have hback : q + (-s) * ((stepDist s η p + 1 : ℕ) : ZMod L) = p := by dsimp [q]; ring
    rw [hback, hp] at hfalse; exact Bool.noConfusion hfalse
  refine Nat.le_antisymm hle ?_
  by_contra! hlt
  set j := stepDist (-s) η q
  have hfalse := hmin (stepDist s η p - 1 - j) (by omega)
  have hshift : p + s * (((stepDist s η p - 1 - j) + 1 : ℕ) : ZMod L) =
      q + (-s) * ((j + 1 : ℕ) : ZMod L) := by
    dsimp [q]; rw [← natCast_sub_add_one (L := L) hlt]; ring
  rw [hshift, (stepDist_spec_of_unit hns q ⟨q, hq⟩).2.1] at hfalse
  exact Bool.noConfusion hfalse

/-- `prevOcc` is a left inverse to `nextOcc` on occupied sites. -/
theorem prevOcc_nextOcc {L : ℕ} [NeZero L] {η : ZMod L → Bool} {p : ZMod L} (hp : η p = true) :
    prevOcc η (nextOcc η p) = p := by
  have hd := stepDist_neg_inv (s := (1 : ZMod L)) (by ring) hp
  unfold prevOcc nextOcc prevDist nextDist
  have h1 : p + ((stepDist 1 η p + 1 : ℕ) : ZMod L) =
      p + 1 * ((stepDist 1 η p + 1 : ℕ) : ZMod L) := by ring
  rw [h1, hd]; ring

/-- `nextOcc` is a left inverse to `prevOcc` on occupied sites. -/
theorem nextOcc_prevOcc {L : ℕ} [NeZero L] {η : ZMod L → Bool} {p : ZMod L} (hp : η p = true) :
    nextOcc η (prevOcc η p) = p := by
  have hd := stepDist_neg_inv (s := (-1 : ZMod L)) (by ring) hp
  unfold nextOcc prevOcc nextDist prevDist
  have h1 : p - ((stepDist (-1) η p + 1 : ℕ) : ZMod L) =
      p + (-1) * ((stepDist (-1) η p + 1 : ℕ) : ZMod L) := by ring
  have hneg : -(-1 : ZMod L) = 1 := by ring
  rw [hneg] at hd; rw [h1, hd]; ring

private lemma card_filter_update_swap {L : ℕ} [NeZero L] (η : ZMod L → Bool)
    {a b : ZMod L} (hab : a ≠ b) (ha : η a = true) (hb : η b = false) :
    (Finset.univ.filter fun x ↦ Function.update (Function.update η a false) b true x).card =
      (Finset.univ.filter fun x ↦ η x).card := by
  let s := Finset.univ.filter fun x ↦ η x
  have has : a ∈ s := Finset.mem_filter.mpr ⟨mem_univ _, ha⟩
  have hbs : b ∉ s := fun h ↦ Bool.noConfusion (hb.symm.trans (Finset.mem_filter.mp h).2)
  have heq : (Finset.univ.filter fun x ↦ Function.update (Function.update η a false) b true x) =
      insert b (s.erase a) := by
    ext x
    simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_insert, Finset.mem_erase, s]
    by_cases hxb : x = b
    · subst hxb; simp [hab.symm]
    · by_cases hxa : x = a
      · subst hxa; simp [hxb]
      · simp [hxb, hxa]
  rw [heq, Finset.card_insert_of_notMem (fun h ↦ hbs (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem has, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨a, has⟩)]

/-- Deterministic move/collide step of the lifted TASEP before stochastic pullback. -/
def detStep (L N : ℕ) [NeZero L] (c : LiftedTasepConfig L N) : LiftedTasepConfig L N :=
  if h : c.occ (c.ptr + 1) then
    { occ := c.occ, ptr := c.ptr + 1, card_occ := c.card_occ, occ_ptr := h }
  else
    have hne : c.ptr ≠ c.ptr + 1 := fun heq ↦ h (heq ▸ c.occ_ptr)
    { occ := Function.update (Function.update c.occ c.ptr false) (c.ptr + 1) true
      ptr := c.ptr + 1
      card_occ := by
        rw [card_filter_update_swap c.occ hne c.occ_ptr (Bool.eq_false_iff.mpr h)]
        exact c.card_occ
      occ_ptr := by simp }

/-- Pointer position after `detStep`: always advances by `+1`. -/
@[simp] theorem detStep_ptr (L N : ℕ) [NeZero L] (c : LiftedTasepConfig L N) :
    (detStep L N c).ptr = c.ptr + 1 := by unfold detStep; split_ifs <;> rfl

/-- Particle occupancy map after `detStep`. -/
theorem detStep_occ (L N : ℕ) [NeZero L] (c : LiftedTasepConfig L N) :
    (detStep L N c).occ =
      if c.occ (c.ptr + 1) then c.occ
      else Function.update (Function.update c.occ c.ptr false) (c.ptr + 1) true := by
  unfold detStep; split_ifs <;> rfl

/-- Explicit inverse of `detStep`, undoing either a collision or a rightward particle hop. -/
def detStepInv (L N : ℕ) [NeZero L] (c : LiftedTasepConfig L N) : LiftedTasepConfig L N :=
  if h : c.occ (c.ptr - 1) then
    { occ := c.occ, ptr := c.ptr - 1, card_occ := c.card_occ, occ_ptr := h }
  else
    have hne : c.ptr ≠ c.ptr - 1 := fun heq ↦ h (heq ▸ c.occ_ptr)
    { occ := Function.update (Function.update c.occ c.ptr false) (c.ptr - 1) true
      ptr := c.ptr - 1
      card_occ := by
        rw [card_filter_update_swap c.occ hne c.occ_ptr (Bool.eq_false_iff.mpr h)]
        exact c.card_occ
      occ_ptr := by simp }

/-- Pointer position after `detStepInv`: always steps back by `-1`. -/
@[simp] theorem detStepInv_ptr (L N : ℕ) [NeZero L] (c : LiftedTasepConfig L N) :
    (detStepInv L N c).ptr = c.ptr - 1 := by unfold detStepInv; split_ifs <;> rfl

/-- Particle occupancy map after `detStepInv`. -/
theorem detStepInv_occ (L N : ℕ) [NeZero L] (c : LiftedTasepConfig L N) :
    (detStepInv L N c).occ =
      if c.occ (c.ptr - 1) then c.occ
      else Function.update (Function.update c.occ c.ptr false) (c.ptr - 1) true := by
  unfold detStepInv; split_ifs <;> rfl

private lemma update_swap_cancel {α : Type*} [DecidableEq α] (η : α → Bool) {a b : α}
    (hab : a ≠ b) (ha : η a = true) (hb : η b = false) :
    Function.update
        (Function.update (Function.update (Function.update η a false) b true) b false) a true =
      η := by
  ext x
  by_cases hx1 : x = a
  · subst hx1; simp [ha]
  · by_cases hx2 : x = b
    · subst hx2; simp [hab.symm, hb]
    · simp [hx1, hx2]

private lemma detStepInv_detStep (L N : ℕ) [NeZero L] (c : LiftedTasepConfig L N) :
    detStepInv L N (detStep L N c) = c := by
  apply LiftedTasepConfig.ext
  · rw [detStepInv_occ, detStep_ptr, add_sub_cancel_right, detStep_occ]
    by_cases h : c.occ (c.ptr + 1) = true
    · simp [h, c.occ_ptr]
    · have hne : c.ptr ≠ c.ptr + 1 := fun heq ↦ h (heq ▸ c.occ_ptr)
      have hupd : (Function.update (Function.update c.occ c.ptr false) (c.ptr + 1) true) c.ptr =
          false := by simp [hne]
      simp only [h, ↓reduceIte, hupd, Bool.false_eq_true]
      exact update_swap_cancel c.occ hne c.occ_ptr (Bool.eq_false_iff.mpr h)
  · rw [detStepInv_ptr, detStep_ptr, add_sub_cancel_right]

private lemma detStep_detStepInv (L N : ℕ) [NeZero L] (c : LiftedTasepConfig L N) :
    detStep L N (detStepInv L N c) = c := by
  apply LiftedTasepConfig.ext
  · rw [detStep_occ, detStepInv_ptr, sub_add_cancel, detStepInv_occ]
    by_cases h : c.occ (c.ptr - 1) = true
    · simp [h, c.occ_ptr]
    · have hne : c.ptr ≠ c.ptr - 1 := fun heq ↦ h (heq ▸ c.occ_ptr)
      have hupd : (Function.update (Function.update c.occ c.ptr false) (c.ptr - 1) true) c.ptr =
          false := by simp [hne]
      simp only [h, ↓reduceIte, hupd, Bool.false_eq_true]
      exact update_swap_cancel c.occ hne c.occ_ptr (Bool.eq_false_iff.mpr h)
  · rw [detStep_ptr, detStepInv_ptr, sub_add_cancel]

/-- The deterministic move/collide map `detStep L N` is a bijection on `LiftedTasepConfig L N`. -/
theorem bijective_detStep (L N : ℕ) [NeZero L] : Function.Bijective (detStep L N) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨detStepInv L N, detStepInv_detStep L N, detStep_detStepInv L N⟩

/-- Cyclic pullback map `(η', p') ↦ (η', prevOcc η' p')` pulling the pointer left. -/
def pullbackStep (L N : ℕ) [NeZero L] (c : LiftedTasepConfig L N) : LiftedTasepConfig L N :=
  ⟨c.occ, prevOcc c.occ c.ptr, c.card_occ, eta_prevOcc c.occ_ptr⟩

/-- Occupancy map under `pullbackStep` is unchanged. -/
@[simp] theorem pullbackStep_occ (L N : ℕ) [NeZero L] (c : LiftedTasepConfig L N) :
    (pullbackStep L N c).occ = c.occ := by rfl

/-- Pointer position under `pullbackStep` moves to `prevOcc`. -/
@[simp] theorem pullbackStep_ptr (L N : ℕ) [NeZero L] (c : LiftedTasepConfig L N) :
    (pullbackStep L N c).ptr = prevOcc c.occ c.ptr := by rfl

/-- Explicit inverse `(η', q) ↦ (η', nextOcc η' q)` of `pullbackStep`. -/
def pullbackStepInv (L N : ℕ) [NeZero L] (c : LiftedTasepConfig L N) : LiftedTasepConfig L N :=
  ⟨c.occ, nextOcc c.occ c.ptr, c.card_occ, eta_nextOcc c.occ_ptr⟩

/-- The cyclic pullback map `pullbackStep L N` is a bijection on `LiftedTasepConfig L N`. -/
theorem bijective_pullbackStep (L N : ℕ) [NeZero L] : Function.Bijective (pullbackStep L N) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨pullbackStepInv L N, fun c ↦ LiftedTasepConfig.ext rfl (nextOcc_prevOcc c.occ_ptr),
      fun c ↦ LiftedTasepConfig.ext rfl (prevOcc_nextOcc c.occ_ptr)⟩

/-- One-step transition matrix of the lifted TASEP with pullback probability `α`. -/
def liftedTasepMatrix (L N : ℕ) [NeZero L] (α : ℝ) :
    Matrix (LiftedTasepConfig L N) (LiftedTasepConfig L N) ℝ :=
  fun c c' ↦
    (if c' = detStep L N c then 1 - α else 0) +
      (if c' = pullbackStep L N (detStep L N c) then α else 0)

/-- Definitional equality for `liftedTasepMatrix`. -/
lemma liftedTasepMatrix_def (L N : ℕ) [NeZero L] (α : ℝ) :
    liftedTasepMatrix L N α = fun c c' ↦
      (if c' = detStep L N c then 1 - α else 0) +
        (if c' = pullbackStep L N (detStep L N c) then α else 0) := by rfl

/-- Entrywise evaluation of `liftedTasepMatrix`. -/
@[simp, grind =]
lemma liftedTasepMatrix_apply (L N : ℕ) [NeZero L] (α : ℝ) (c c' : LiftedTasepConfig L N) :
    liftedTasepMatrix L N α c c' =
      (if c' = detStep L N c then 1 - α else 0) +
        (if c' = pullbackStep L N (detStep L N c) then α else 0) := by rfl

private noncomputable def detPerm (L N : ℕ) [NeZero L] : Equiv.Perm (LiftedTasepConfig L N) :=
  Equiv.ofBijective (detStep L N) (bijective_detStep L N)

private noncomputable def pullbackDetPerm (L N : ℕ) [NeZero L] :
    Equiv.Perm (LiftedTasepConfig L N) :=
  (detPerm L N).trans (Equiv.ofBijective (pullbackStep L N) (bijective_pullbackStep L N))

private lemma liftedTasepMatrix_eq_convex_perm (L N : ℕ) [NeZero L] (α : ℝ) :
    liftedTasepMatrix L N α =
      (1 - α) • (detPerm L N).permMatrix ℝ + α • (pullbackDetPerm L N).permMatrix ℝ := by
  ext c c'
  simp only [liftedTasepMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq]
  have h1 : (detPerm L N) c = detStep L N c := rfl
  have h2 : (pullbackDetPerm L N) c = pullbackStep L N (detStep L N c) := rfl
  rw [h1, h2]
  by_cases hc1 : c' = detStep L N c <;>
    by_cases hc2 : c' = pullbackStep L N (detStep L N c) <;>
    simp [hc1, hc2, eq_comm]

/-- For all `α ∈ [0, 1]`, the lifted TASEP transition matrix is doubly stochastic. -/
theorem liftedTasepMatrix_mem_doublyStochastic {L N : ℕ} [NeZero L] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    liftedTasepMatrix L N α ∈ doublyStochastic ℝ (LiftedTasepConfig L N) := by
  rw [liftedTasepMatrix_eq_convex_perm]
  exact convex_doublyStochastic permMatrix_mem_doublyStochastic permMatrix_mem_doublyStochastic
    (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 α)

/-- For all `α ∈ [0, 1]`, `liftedTasepMatrix L N α` is a row-stochastic matrix. -/
theorem liftedTasepMatrix_isStochasticMatrix {L N : ℕ} [NeZero L] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsStochasticMatrix (liftedTasepMatrix L N α) := by
  obtain ⟨hnonneg, hrow, _⟩ :=
    mem_doublyStochastic_iff_sum.mp
      (liftedTasepMatrix_mem_doublyStochastic (L := L) (N := N) hα0 hα1)
  exact ⟨hnonneg, hrow⟩

/-- The uniform distribution on lifted TASEP configurations is stationary for every `α ∈ [0, 1]`. -/
theorem uniform_isStationaryMeasure_liftedTasep {L N : ℕ} [NeZero L] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsStationaryMeasure (liftedTasepMatrix L N α) (uniformLiftedTasep L N) := by
  rw [isStationaryMeasure_iff]
  have hunif : uniformLiftedTasep L N =
      (1 / (Fintype.card (LiftedTasepConfig L N) : ℝ)) • (1 : LiftedTasepConfig L N → ℝ) := by
    ext c; simp
  rw [hunif, smul_vecMul,
    one_vecMul_of_mem_doublyStochastic (liftedTasepMatrix_mem_doublyStochastic hα0 hα1)]

/-- Number of empty sites strictly between `prevOcc c.occ c.ptr` and `c.ptr`. -/
def emptyGapBehind {L N : ℕ} [NeZero L] (c : LiftedTasepConfig L N) : ℕ := prevDist c.occ c.ptr

/-- Cyclic separation between `c.ptr` and `prevOcc c.occ c.ptr` in terms of `emptyGapBehind c`. -/
theorem ptr_sub_prevOcc {L N : ℕ} [NeZero L] (c : LiftedTasepConfig L N) :
    c.ptr - prevOcc c.occ c.ptr = ((emptyGapBehind c + 1 : ℕ) : ZMod L) := by
  unfold prevOcc emptyGapBehind; simp

/-- Expected one-step pointer drift conditioned on configuration `c`. -/
def expectedPointerDrift {L N : ℕ} [NeZero L] (c : LiftedTasepConfig L N) (α : ℝ) : ℝ :=
  if c.occ (c.ptr + 1) then 1 - α else 1 - α * ((emptyGapBehind c : ℝ) + 2)

/-- Definitional equality for `expectedPointerDrift`. -/
lemma expectedPointerDrift_def {L N : ℕ} [NeZero L] (c : LiftedTasepConfig L N) (α : ℝ) :
    expectedPointerDrift c α =
      if c.occ (c.ptr + 1) then 1 - α else 1 - α * ((emptyGapBehind c : ℝ) + 2) := by rfl

/-- Pointwise evaluation of `expectedPointerDrift`. -/
@[simp, grind =]
lemma expectedPointerDrift_apply {L N : ℕ} [NeZero L] (c : LiftedTasepConfig L N) (α : ℝ) :
    expectedPointerDrift c α =
      if c.occ (c.ptr + 1) then 1 - α else 1 - α * ((emptyGapBehind c : ℝ) + 2) := by rfl

private lemma natCast_eq_zero_impossible {L m : ℕ} (hpos : 0 < m) (hlt : m < L)
    (h0 : (m : ZMod L) = 0) : False := by
  have hval := ZMod.val_cast_of_lt hlt; rw [h0, ZMod.val_zero] at hval; omega

private lemma emptyGapBehind_add_one_lt_of_two_le {L N : ℕ} [NeZero L] (hN2 : 2 ≤ N)
    (c : LiftedTasepConfig L N) : emptyGapBehind c + 1 < L := by
  have hcard : 1 < (Finset.univ.filter fun x ↦ c.occ x).card := by rw [c.card_occ]; exact hN2
  obtain ⟨y, hy_mem, hy_ne⟩ := Finset.exists_mem_ne hcard c.ptr
  have hpy : c.ptr - y ≠ 0 := sub_ne_zero.mpr hy_ne.symm
  have hm_pos : 0 < (c.ptr - y).val :=
    Nat.pos_of_ne_zero (fun h ↦ hpy ((ZMod.val_eq_zero (c.ptr - y)).mp h))
  have hm_lt : (c.ptr - y).val < L := ZMod.val_lt (c.ptr - y)
  have hle : prevDist c.occ c.ptr ≤ (c.ptr - y).val - 1 := by
    refine prevDist_le_of_occ c.ptr (by omega) ?_
    have hcast : (((c.ptr - y).val - 1 + 1 : ℕ) : ZMod L) = c.ptr - y := by
      rw [Nat.sub_add_cancel hm_pos, ZMod.natCast_zmod_val]
    rw [hcast, sub_sub_cancel]; exact (Finset.mem_filter.mp hy_mem).2
  unfold emptyGapBehind; omega

private lemma emptyGapBehind_detStep {L N : ℕ} [NeZero L] (hN2 : 2 ≤ N)
    (c : LiftedTasepConfig L N) :
    emptyGapBehind (detStep L N c) =
      if c.occ (c.ptr + 1) then 0 else emptyGapBehind c + 1 := by
  unfold emptyGapBehind; rw [detStep_occ, detStep_ptr]
  by_cases h1 : c.occ (c.ptr + 1) = true
  · simp only [h1, ↓reduceIte]
    have hocc0 : c.occ ((c.ptr + 1) - ((0 + 1 : ℕ) : ZMod L)) = true := by simpa using c.occ_ptr
    exact Nat.eq_zero_of_le_zero (prevDist_le_of_occ (c.ptr + 1) (NeZero.pos L) hocc0)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have hg_lt : prevDist c.occ c.ptr + 1 < L := emptyGapBehind_add_one_lt_of_two_le hN2 c
    have hne1 : c.ptr + 1 ≠ c.ptr := fun heq ↦ h1 (heq.symm ▸ c.occ_ptr)
    set η₁ := Function.update (Function.update c.occ c.ptr false) (c.ptr + 1) true
    have hq_occ : c.occ (prevOcc c.occ c.ptr) = true := eta_prevOcc c.occ_ptr
    have hq_ne_ptr : prevOcc c.occ c.ptr ≠ c.ptr := fun heq ↦
      natCast_eq_zero_impossible (L := L) (m := prevDist c.occ c.ptr + 1) (Nat.succ_pos _) hg_lt
        (by
          have hsub : c.ptr - prevOcc c.occ c.ptr = 0 := sub_eq_zero.mpr heq.symm
          unfold prevOcc at hsub; rw [sub_sub_cancel] at hsub; exact hsub)
    have hq_ne_next : prevOcc c.occ c.ptr ≠ c.ptr + 1 := fun heq ↦ h1 (heq ▸ hq_occ)
    have hle : prevDist η₁ (c.ptr + 1) ≤ prevDist c.occ c.ptr + 1 := by
      refine prevDist_le_of_occ (η := η₁) (c.ptr + 1) hg_lt ?_
      have hshift : (c.ptr + 1) - ((prevDist c.occ c.ptr + 1 + 1 : ℕ) : ZMod L) =
          prevOcc c.occ c.ptr := by unfold prevOcc; push_cast; ring
      rw [hshift]; simp [η₁, hq_ne_next, hq_ne_ptr, hq_occ]
    refine Nat.le_antisymm hle ?_
    by_contra! hlt
    have hex : ∃ y : ZMod L, η₁ y = true := ⟨c.ptr + 1, by simp [η₁]⟩
    have htrue_new : η₁ ((c.ptr + 1) - ((prevDist η₁ (c.ptr + 1) + 1 : ℕ) : ZMod L)) = true :=
      (prevDist_spec_of_exists (c.ptr + 1) hex).2.1
    rcases Nat.eq_zero_or_pos (prevDist η₁ (c.ptr + 1)) with h0 | hpos
    · rw [h0] at htrue_new
      have hsub0 : (c.ptr + 1) - ((0 + 1 : ℕ) : ZMod L) = c.ptr := by simp
      have hfalse_new : η₁ c.ptr = false := by simp [η₁, hne1.symm]
      rw [hsub0, hfalse_new] at htrue_new; exact Bool.noConfusion htrue_new
    · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      have hi_lt : i < prevDist c.occ c.ptr := by omega
      have hsubi : (c.ptr + 1) - ((prevDist η₁ (c.ptr + 1) + 1 : ℕ) : ZMod L) =
          c.ptr - ((i + 1 : ℕ) : ZMod L) := by rw [hi]; push_cast; ring
      rw [hsubi] at htrue_new
      have hne_ptr : c.ptr - ((i + 1 : ℕ) : ZMod L) ≠ c.ptr := fun heq ↦
        natCast_eq_zero_impossible (L := L) (m := i + 1) (Nat.succ_pos i) (by omega) (by
          have hsub : c.ptr - (c.ptr - ((i + 1 : ℕ) : ZMod L)) = 0 := sub_eq_zero.mpr heq.symm
          rw [sub_sub_cancel] at hsub; exact hsub)
      have hne_next : c.ptr - ((i + 1 : ℕ) : ZMod L) ≠ c.ptr + 1 := fun heq ↦
        natCast_eq_zero_impossible (L := L) (m := i + 2) (by omega) (by omega) (by
          have hstep : c.ptr - (c.ptr + 1) = ((i + 1 : ℕ) : ZMod L) := by
            rw [← heq, sub_sub_cancel]
          have hzero : ((i + 2 : ℕ) : ZMod L) = ((i + 1 : ℕ) : ZMod L) + 1 := by push_cast; ring
          rw [hzero, ← hstep]; ring)
      have hocc_old := (prevDist_spec_of_exists c.ptr ⟨c.ptr, c.occ_ptr⟩).2.2 i hi_lt
      have hocc_new : η₁ (c.ptr - ((i + 1 : ℕ) : ZMod L)) = false := by
        dsimp only [η₁]
        rw [Function.update_of_ne hne_next, Function.update_of_ne hne_ptr, hocc_old]
      rw [hocc_new] at htrue_new; exact Bool.noConfusion htrue_new

private lemma expectedPointerDrift_eq_detStep {L N : ℕ} [NeZero L] (hN2 : 2 ≤ N)
    (c : LiftedTasepConfig L N) (α : ℝ) :
    expectedPointerDrift c α = 1 - α * ((emptyGapBehind (detStep L N c) : ℝ) + 1) := by
  rw [expectedPointerDrift_apply, emptyGapBehind_detStep hN2 c]
  by_cases h1 : c.occ (c.ptr + 1) = true
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring

private lemma sum_prevDist_add_one_eq_card {L : ℕ} [NeZero L] {s : Finset (ZMod L)}
    (hs : s.Nonempty) :
    ∑ p ∈ s, (prevDist (fun x ↦ decide (x ∈ s)) p + 1) = L := by
  let η : ZMod L → Bool := fun x ↦ decide (x ∈ s)
  let f : ZMod L → ZMod L := fun x ↦ if x ∈ s then x else nextOcc η x
  have hex : ∃ y : ZMod L, η y = true := by obtain ⟨y, hy⟩ := hs; exact ⟨y, decide_eq_true hy⟩
  have hf_mem : ∀ x ∈ (Finset.univ : Finset (ZMod L)), f x ∈ s := fun x _ ↦ by
    simp only [f]; split_ifs with hxs
    · exact hxs
    · exact of_decide_eq_true (nextDist_spec_of_exists x hex).2.1
  have hpart := Finset.card_eq_sum_card_fiberwise (f := f) (t := s) hf_mem
  rw [Finset.card_univ, ZMod.card] at hpart
  refine Eq.trans (Finset.sum_congr rfl fun p hps ↦ ?_) hpart.symm
  have hp_occ : η p = true := decide_eq_true hps
  obtain ⟨hd_lt, _, hmin_prev⟩ := prevDist_spec_of_exists p ⟨p, hp_occ⟩
  have hfiber : (Finset.univ.filter fun x : ZMod L ↦ f x = p) =
      (Finset.range (prevDist η p + 1)).image (fun j : ℕ ↦ p - (j : ZMod L)) := by
    ext x; simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    refine ⟨fun hfx ↦ ?_, ?_⟩
    · by_cases hxs : x ∈ s
      · exact ⟨0, Nat.succ_pos _, by simpa [f, hxs, eq_comm] using hfx⟩
      · have hnext : nextOcc η x = p := by simpa [f, hxs] using hfx
        obtain ⟨_, _, hmin_next⟩ := nextDist_spec_of_exists x hex
        have hm_lt_d : nextDist η x < prevDist η p := by
          by_contra! hd_le_m
          by_cases heq : prevDist η p = nextDist η x
          · have hprev_eq : prevOcc η p = x := by
              unfold prevOcc; rw [heq, ← hnext]; unfold nextOcc; exact add_sub_cancel_right x _
            exact hxs (of_decide_eq_true (hprev_eq ▸ eta_prevOcc hp_occ))
          · have hd_lt_m : prevDist η p < nextDist η x := Nat.lt_of_le_of_ne hd_le_m heq
            set mx := nextDist η x
            have hfalse := hmin_next (mx - 1 - prevDist η p) (by omega)
            have hx_eq : x = p - ((mx + 1 : ℕ) : ZMod L) := by
              rw [← hnext]; unfold nextOcc; exact (add_sub_cancel_right x _).symm
            have hshift : x + (((mx - 1 - prevDist η p) + 1 : ℕ) : ZMod L) = prevOcc η p := by
              unfold prevOcc; rw [hx_eq, ← natCast_sub_add_one (L := L) hd_lt_m]; ring
            rw [hshift, eta_prevOcc hp_occ] at hfalse; exact Bool.noConfusion hfalse
        refine ⟨nextDist η x + 1, Nat.succ_lt_succ hm_lt_d, ?_⟩
        rw [← hnext]; unfold nextOcc; exact add_sub_cancel_right x _
    · rintro ⟨j, hj_lt, rfl⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · simp [f, hps]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj_pos)
        have hm_lt : m < prevDist η p := Nat.lt_of_succ_lt_succ hj_lt
        have hnot_s : p - ((m + 1 : ℕ) : ZMod L) ∉ s := fun hmem ↦
          Bool.noConfusion ((hmin_prev m hm_lt).symm.trans (decide_eq_true hmem))
        simp only [f, hnot_s, ↓reduceIte]
        have hdist_eq : nextDist η (p - ((m + 1 : ℕ) : ZMod L)) = m := by
          refine Nat.le_antisymm (nextDist_le_of_occ _ (by omega) (by simpa using hp_occ)) ?_
          by_contra! hi_lt
          set k := nextDist η (p - ((m + 1 : ℕ) : ZMod L))
          have hfalse := hmin_prev (m - 1 - k) (by omega)
          have hshift : p - (((m - 1 - k) + 1 : ℕ) : ZMod L) =
              nextOcc η (p - ((m + 1 : ℕ) : ZMod L)) := by
            change p - (((m - 1 - k) + 1 : ℕ) : ZMod L) =
              (p - ((m + 1 : ℕ) : ZMod L)) + ((k + 1 : ℕ) : ZMod L)
            rw [← natCast_sub_add_one (L := L) hi_lt]; ring
          rw [hshift, (nextDist_spec_of_exists _ hex).2.1] at hfalse; exact Bool.noConfusion hfalse
        unfold nextOcc; rw [hdist_eq, sub_add_cancel]
  rw [hfiber, Finset.card_image_of_injOn]
  · exact (Finset.card_range _).symm
  · intro j₁ hj₁ j₂ hj₂ heq
    have hj₁_lt : j₁ < L := Nat.lt_of_lt_of_le (Finset.mem_range.mp hj₁) hd_lt
    have hj₂_lt : j₂ < L := Nat.lt_of_lt_of_le (Finset.mem_range.mp hj₂) hd_lt
    rw [← ZMod.val_cast_of_lt hj₁_lt, sub_right_inj.mp heq, ZMod.val_cast_of_lt hj₂_lt]

private lemma sum_emptyGapBehind_add_one {L N : ℕ} [NeZero L] (hN1 : 1 ≤ N) :
    ∑ c : LiftedTasepConfig L N, (emptyGapBehind c + 1) = L * Nat.choose L N := by
  rw [← Equiv.sum_comp (configSigmaEquiv L N).symm, Fintype.sum_sigma]
  have hfiber : ∀ s : Finset.powersetCard N (Finset.univ : Finset (ZMod L)),
      ∑ p : {p : ZMod L // p ∈ s.1},
        (emptyGapBehind ((configSigmaEquiv L N).symm ⟨s, p⟩) + 1) = L := fun s ↦ by
    have hcard_s : s.1.card = N := (Finset.mem_powersetCard.mp s.2).2
    have hcoe : ∑ p : {p : ZMod L // p ∈ s.1},
        (emptyGapBehind ((configSigmaEquiv L N).symm ⟨s, p⟩) + 1) =
        ∑ p ∈ s.1, (prevDist (fun x ↦ decide (x ∈ s.1)) p + 1) := by
      rw [← Finset.sum_coe_sort s.1]; rfl
    rw [hcoe]; exact sum_prevDist_add_one_eq_card (Finset.card_pos.mp (by omega))
  simp only [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_powersetCard, ZMod.card, smul_eq_mul, mul_comm]

/-- Sum of expected one-step pointer drifts over all lifted TASEP configurations for `2 ≤ N`. -/
theorem sum_expectedPointerDrift {L N : ℕ} [NeZero L] (hN2 : 2 ≤ N) (α : ℝ) :
    ∑ c : LiftedTasepConfig L N, expectedPointerDrift c α =
      (Fintype.card (LiftedTasepConfig L N) : ℝ) - α * (L : ℝ) * (Nat.choose L N : ℝ) := by
  have hrew : ∑ c : LiftedTasepConfig L N, expectedPointerDrift c α =
      ∑ c : LiftedTasepConfig L N,
        (1 - α * ((emptyGapBehind ((detPerm L N) c) : ℝ) + 1)) :=
    Finset.sum_congr rfl fun c _ ↦ expectedPointerDrift_eq_detStep hN2 c α
  rw [hrew, Equiv.sum_comp (detPerm L N)
      (fun c : LiftedTasepConfig L N ↦ 1 - α * ((emptyGapBehind c : ℝ) + 1))]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum]
  have hsum_nat : (∑ c : LiftedTasepConfig L N, ((emptyGapBehind c : ℝ) + 1)) =
      (L : ℝ) * (Nat.choose L N : ℝ) := by
    exact_mod_cast sum_emptyGapBehind_add_one (L := L) (N := N) (by omega)
  rw [hsum_nat]; ring

/-- Equilibrium-averaged pointer drift `⟨v_p⟩ = ∑_c π(c) v_p(c)`. -/
noncomputable def equilibriumPointerDrift (L N : ℕ) [NeZero L] (α : ℝ) : ℝ :=
  ∑ c : LiftedTasepConfig L N, uniformLiftedTasep L N c * expectedPointerDrift c α

/-- Definitional equality for `equilibriumPointerDrift`. -/
lemma equilibriumPointerDrift_def (L N : ℕ) [NeZero L] (α : ℝ) :
    equilibriumPointerDrift L N α =
      ∑ c : LiftedTasepConfig L N, uniformLiftedTasep L N c * expectedPointerDrift c α := by rfl

/-- Exact equilibrium-averaged pointer drift identity `⟨v_p⟩ = 1 - α / ρ̄` with `ρ̄ = N / L`. -/
theorem equilibriumPointerDrift_eq {L N : ℕ} [NeZero L] (hN2 : 2 ≤ N) (hNL : N ≤ L) (α : ℝ) :
    equilibriumPointerDrift L N α = 1 - α / ((N : ℝ) / (L : ℝ)) := by
  rw [equilibriumPointerDrift_def]
  simp only [uniformLiftedTasep_apply, one_div, ← Finset.mul_sum, sum_expectedPointerDrift hN2 α,
    card_liftedTasepConfig, Nat.cast_mul]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hC_ne : (Nat.choose L N : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hNL))
  field_simp

/-- At the critical pullback `α = ρ̄ = N / L`, the equilibrium pointer drift vanishes. -/
theorem equilibriumPointerDrift_crit_eq_zero {L N : ℕ} [NeZero L] (hN2 : 2 ≤ N) (hNL : N ≤ L) :
    equilibriumPointerDrift L N ((N : ℝ) / (L : ℝ)) = 0 := by
  rw [equilibriumPointerDrift_eq hN2 hNL]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  field_simp; ring

/-- Coarse-grained local pointer drift `v_p(ρ_ℓ, α) = (ρ_ℓ - α) / ρ_ℓ`. -/
noncomputable def coarseGrainedPointerDrift (ρ_ℓ α : ℝ) : ℝ := (ρ_ℓ - α) / ρ_ℓ

/-- Definitional equality for `coarseGrainedPointerDrift`. -/
lemma coarseGrainedPointerDrift_def (ρ_ℓ α : ℝ) :
    coarseGrainedPointerDrift ρ_ℓ α = (ρ_ℓ - α) / ρ_ℓ := by rfl

/-- Pointwise evaluation of `coarseGrainedPointerDrift`. -/
@[simp, grind =]
lemma coarseGrainedPointerDrift_apply (ρ_ℓ α : ℝ) :
    coarseGrainedPointerDrift ρ_ℓ α = (ρ_ℓ - α) / ρ_ℓ := by rfl

/-- At critical pullback `α = ρ̄`, `v_p(ρ_ℓ, ρ̄) = (ρ_ℓ - ρ̄) / ρ_ℓ`. -/
theorem criticalCoarseGrainedPointerDrift (ρbar ρ_ℓ : ℝ) :
    coarseGrainedPointerDrift ρ_ℓ ρbar = (ρ_ℓ - ρbar) / ρ_ℓ := by rfl

/-- Velocity trapping on the high-density side (`ρbar < ρ_ℓ`): rightward drift `v_p > 0`. -/
theorem coarseGrainedPointerDrift_pos_of_gt {ρbar ρ_ℓ : ℝ} (hρ : 0 < ρ_ℓ) (hgt : ρbar < ρ_ℓ) :
    0 < coarseGrainedPointerDrift ρ_ℓ ρbar := by
  rw [coarseGrainedPointerDrift_apply]; exact div_pos (sub_pos.mpr hgt) hρ

/-- Velocity trapping on the low-density side (`ρ_ℓ < ρbar`): leftward drift `v_p < 0`. -/
theorem coarseGrainedPointerDrift_neg_of_lt {ρbar ρ_ℓ : ℝ} (hρ : 0 < ρ_ℓ) (hlt : ρ_ℓ < ρbar) :
    coarseGrainedPointerDrift ρ_ℓ ρbar < 0 := by
  rw [coarseGrainedPointerDrift_apply]; exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) hρ

/-- Signed one-step pointer displacement from `c` to `c'`: `+1` if no pullback occurs
(`c'.ptr = c.ptr + 1`), and `-g` where `g` is the empty gap behind `c.ptr + 1` in `c'`. -/
def stepPointerDisplacement {L N : ℕ} [NeZero L] (c c' : LiftedTasepConfig L N) : ℝ :=
  if c'.ptr = c.ptr + 1 then 1 else -((prevDist c'.occ (c.ptr + 1) : ℕ) : ℝ)

/-- For `2 ≤ N`, `expectedPointerDrift c α` equals the transition-weighted sum of
`stepPointerDisplacement c c'` under `liftedTasepMatrix L N α c`. -/
theorem expectedPointerDrift_eq_sum_liftedTasepMatrix {L N : ℕ} [NeZero L] (hN2 : 2 ≤ N)
    (c : LiftedTasepConfig L N) (α : ℝ) :
    ∑ c' : LiftedTasepConfig L N,
        liftedTasepMatrix L N α c c' * stepPointerDisplacement c c' =
      expectedPointerDrift c α := by
  set d₁ := detStep L N c
  set d₂ := pullbackStep L N d₁
  have hd₂_ne_ptr : d₂.ptr ≠ c.ptr + 1 := by
    intro heq
    have hgap : emptyGapBehind d₁ + 1 < L := emptyGapBehind_add_one_lt_of_two_le hN2 d₁
    have hsub : d₁.ptr - d₂.ptr = ((emptyGapBehind d₁ + 1 : ℕ) : ZMod L) := by
      simpa [d₂, pullbackStep_ptr] using ptr_sub_prevOcc d₁
    rw [detStep_ptr, heq, sub_self] at hsub
    exact natCast_eq_zero_impossible (Nat.succ_pos _) hgap hsub.symm
  have hdisp1 : stepPointerDisplacement c d₁ = 1 := by
    simp [stepPointerDisplacement, d₁]
  have hdisp2 : stepPointerDisplacement c d₂ = -(emptyGapBehind d₁ : ℝ) := by
    dsimp only [stepPointerDisplacement]
    simp only [hd₂_ne_ptr, ↓reduceIte]
    simp [d₂, emptyGapBehind, d₁]
  simp only [liftedTasepMatrix_apply, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change (1 - α) * stepPointerDisplacement c d₁ + α * stepPointerDisplacement c d₂ =
    expectedPointerDrift c α
  rw [hdisp1, hdisp2, expectedPointerDrift_eq_detStep hN2]
  ring

/-- Concrete lifted TASEP configuration on `L = 4, N = 3` (`• • ◦ •` with pointer at site `1`). -/
def witnessConfig43 : LiftedTasepConfig 4 3 where
  occ := fun x ↦ decide (x = 0 ∨ x = 1 ∨ x = 3)
  ptr := 1
  card_occ := by decide
  occ_ptr := by decide

/-- Concrete lifted TASEP configuration on `L = 4, N = 2` (`• • ◦ ◦` with pointer at site `1`). -/
def witnessConfig42 : LiftedTasepConfig 4 2 where
  occ := fun x ↦ decide (x = 0 ∨ x = 1)
  ptr := 1
  card_occ := by decide
  occ_ptr := by decide

/-- Nonemptiness of `LiftedTasepConfig 4 2` witnessed by `witnessConfig42`. -/
theorem nonempty_liftedTasepConfig_4_2 : Nonempty (LiftedTasepConfig 4 2) := ⟨witnessConfig42⟩

private lemma prevOcc_two_eq_zero_of_occ {η : ZMod 4 → Bool} (h0 : η 0 = true) (h1 : η 1 = false) :
    prevOcc η 2 = 0 := by
  have hdist : prevDist η 2 = 1 := by
    refine Nat.le_antisymm (prevDist_le_of_occ (2 : ZMod 4) (by decide) (by simpa using h0)) ?_
    by_contra! hlt
    have h0_eq : prevDist η 2 = 0 := by omega
    have hspec := (prevDist_spec_of_exists (2 : ZMod 4) ⟨0, h0⟩).2.1
    unfold prevOcc at hspec; rw [h0_eq] at hspec
    have hsub : (2 : ZMod 4) - ((0 + 1 : ℕ) : ZMod 4) = 1 := by decide
    rw [hsub, h1] at hspec; exact Bool.noConfusion hspec
  unfold prevOcc; rw [hdist]; decide

/-- Evaluation of `detStep` on `witnessConfig42`: pointer advances to site `2`. -/
theorem detStep_witnessConfig42_ptr : (detStep 4 2 witnessConfig42).ptr = 2 := by
  rw [detStep_ptr]; decide

/-- Evaluation of `pullbackStep ∘ detStep` on `witnessConfig42`: pointer pulls back to site `0`. -/
theorem pullback_detStep_witnessConfig42_ptr :
    (pullbackStep 4 2 (detStep 4 2 witnessConfig42)).ptr = 0 := by
  have hc : witnessConfig42.occ (witnessConfig42.ptr + 1) = false := by decide
  rw [pullbackStep_ptr, detStep_witnessConfig42_ptr]
  refine prevOcc_two_eq_zero_of_occ ?_ ?_ <;>
    · rw [detStep_occ]; simp only [hc, Bool.false_eq_true, ↓reduceIte]; decide

/-- Evaluation of `pullbackStep ∘ detStep` on `witnessConfig43`: pointer pulls back to site `0`. -/
theorem pullback_detStep_witnessConfig43_ptr :
    (pullbackStep 4 3 (detStep 4 3 witnessConfig43)).ptr = 0 := by
  have hc : witnessConfig43.occ (witnessConfig43.ptr + 1) = false := by decide
  rw [pullbackStep_ptr, detStep_ptr]
  have hp2 : witnessConfig43.ptr + 1 = (2 : ZMod 4) := by decide
  rw [hp2]; refine prevOcc_two_eq_zero_of_occ ?_ ?_ <;>
    · rw [detStep_occ]; simp only [hc, Bool.false_eq_true, ↓reduceIte]; decide

end Papers.arxiv_2503_10575
