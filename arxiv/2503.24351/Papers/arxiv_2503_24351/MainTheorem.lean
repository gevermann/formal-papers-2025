module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, "Lifting for Arbitrary
   Gadgets", arXiv:2503.24351, https://arxiv.org/abs/2503.24351. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2503_24351.Defs
public import Papers.arxiv_2503_24351.MatrixHelpers
import CslibFrontier.Computability.Communication.DistinctRows
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.DecisionTree.Sensitivity
import CslibFrontier.Computability.QueryComplexity.Threshold
import CslibFrontier.Foundations.Data.BitString.Parity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_24351.DenseRectangle

/-!
# Sensitivity Lifting for Arbitrary Gadgets (`arXiv:2503.24351`, Theorem 1 & Theorem 2)

This module formalizes Section 4 (Proof of Theorem 1) and Theorem 2 (the XOR lemma) of Siddharth
Iyer, *Lifting for Arbitrary Gadgets* (`arXiv:2503.24351`), over an arbitrary field `R`:
- Row/column deduplication (`dedupGadget`) ensuring `|X'|, |Y'| ≤ 2 ^ rk_R(g')` via
  `Cslib.Communication.card_image_le_two_pow_rank`.
- Recursive protocol construction (`build_submatrix_protocol`) combining
  `dense_monochromatic_rectangle_mul` (`lem:dense-rectangle`), `rank_decrement_of_monoRect`
  (`eq:rank-decrement`), and `ecomplexityFun_le_four_mul_of_leafCount_le_pow` (`fact:rebalancing`).
- `sensitivity_lifting_upper_field` and `sensitivity_lifting_field`: the main sensitivity lifting
  bound in terms of both `log₂ C(f ∘ g)` and `D(f ∘ g)` over any field `R`.
- `main_theorem` (`thm:main`): exact statement of Theorem 1 over `ℝ` with `c₀ = 5`, `c = 1 / 376`.
- `xor_lemma` (`thm:xor-lemma`): specialization of Theorem 1 to `f = parity n`.
-/

public section

namespace Papers.arxiv_2503_24351

open Cslib Cslib.Communication
open scoped Matrix

/-! ## 1. Row and Column Deduplication of a Gadget -/

/-- Distinct-row signatures of a 2-party Boolean gadget `g : X → Y → Bool`. -/
noncomputable def rowSigSet {X Y : Type*} [Fintype X] (g : X → Y → Bool) :
    Finset (Y → Bool) := by
  classical
  exact Finset.univ.image (fun x : X ↦ g x)

/-- Distinct-column signatures of `g` after collapsing duplicate rows. -/
noncomputable def colSigSet {X Y : Type*} [Fintype X] [Fintype Y] (g : X → Y → Bool) :
    Finset (rowSigSet g → Bool) := by
  classical
  exact Finset.univ.image (fun y : Y ↦ fun rx : rowSigSet g ↦ rx.1 y)

private theorem nonempty_rowSigSet {X Y : Type*} [Fintype X] [Nonempty X] (g : X → Y → Bool) :
    Nonempty (rowSigSet g) := by
  classical
  let x := Classical.arbitrary X
  exact ⟨⟨g x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩⟩

private theorem nonempty_colSigSet {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (g : X → Y → Bool) :
    Nonempty (colSigSet g) := by
  classical
  let y := Classical.arbitrary Y
  exact ⟨⟨fun rx ↦ rx.1 y, Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩⟩

/-- Canonical row representative in `X` for each row signature. -/
private noncomputable def repRow {X Y : Type*} [Fintype X] {g : X → Y → Bool}
    (rx : rowSigSet g) : X := by
  classical
  exact Classical.choose (Finset.mem_image.mp rx.2)

private theorem repRow_spec {X Y : Type*} [Fintype X] {g : X → Y → Bool} (rx : rowSigSet g) :
    g (repRow rx) = rx.1 := by
  classical
  exact (Classical.choose_spec (Finset.mem_image.mp rx.2)).2

/-- Canonical column representative in `Y` for each column signature. -/
private noncomputable def repCol {X Y : Type*} [Fintype X] [Fintype Y] {g : X → Y → Bool}
    (cy : colSigSet g) : Y := by
  classical
  exact Classical.choose (Finset.mem_image.mp cy.2)

private theorem repCol_spec {X Y : Type*} [Fintype X] [Fintype Y] {g : X → Y → Bool}
    (cy : colSigSet g) :
    (fun rx : rowSigSet g ↦ rx.1 (repCol cy)) = cy.1 := by
  classical
  exact (Classical.choose_spec (Finset.mem_image.mp cy.2)).2

/-- Row- and column-deduplicated canonical gadget `dedupGadget g`. -/
noncomputable def dedupGadget {X Y : Type*} [Fintype X] [Fintype Y] (g : X → Y → Bool) :
    rowSigSet g → colSigSet g → Bool :=
  fun rx cy ↦ g (repRow rx) (repCol cy)

private noncomputable def projRow {X Y : Type*} [Fintype X] (g : X → Y → Bool) (x : X) :
    rowSigSet g := by
  classical
  exact ⟨g x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩

private noncomputable def projCol {X Y : Type*} [Fintype X] [Fintype Y] (g : X → Y → Bool)
    (y : Y) : colSigSet g := by
  classical
  exact ⟨fun rx ↦ rx.1 y, Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩

private theorem dedupGadget_proj {X Y : Type*} [Fintype X] [Fintype Y] (g : X → Y → Bool)
    (x : X) (y : Y) :
    dedupGadget g (projRow g x) (projCol g y) = g x y := by
  unfold dedupGadget
  have hrx : g (repRow (g := g) (projRow g x)) = g x := by
    rw [repRow_spec (g := g)]; rfl
  have hcy := congrFun (repCol_spec (g := g) (projCol g y)) (projRow g x)
  calc
    g (repRow (projRow g x)) (repCol (projCol g y))
      = g x (repCol (projCol g y)) := congrFun hrx _
    _ = (projRow g x).1 (repCol (projCol g y)) := rfl
    _ = (projCol g y).1 (projRow g x) := hcy
    _ = g x y := rfl

private theorem dedupGadget_eval_eq {X Y : Type*} [Fintype X] [Fintype Y] (g : X → Y → Bool)
    (rx : rowSigSet g) (y : Y) :
    dedupGadget g rx (projCol g y) = rx.1 y := by
  unfold dedupGadget
  rw [repRow_spec (g := g)]
  exact congrFun (repCol_spec (g := g) (projCol g y)) rx

private theorem ecomplexityFun_dedupGadget_eq {X Y : Type*} [Fintype X] [Fintype Y]
    (g : X → Y → Bool) :
    Protocol.ecomplexityFun (dedupGadget g) = Protocol.ecomplexityFun g := by
  apply le_antisymm
  · exact Protocol.ecomplexityFun_comap_le g (repRow (g := g)) (repCol (g := g))
  · have h := Protocol.ecomplexityFun_comap_le (dedupGadget g) (projRow g) (projCol g)
    have heq : (fun x y ↦ dedupGadget g (projRow g x) (projCol g y)) = g := by
      funext x y; exact dedupGadget_proj g x y
    rwa [heq] at h

private theorem monoCoverNumber_composeGadget_dedupGadget_le {n : ℕ} {X Y : Type*}
    [Fintype X] [Fintype Y] (f : BooleanFunction n) (g : X → Y → Bool) :
    monoCoverNumber (composeGadget f (dedupGadget g)) ≤ monoCoverNumber (composeGadget f g) :=
  monoCoverNumber_comap_le (composeGadget f g)
    (fun (x : Fin n → rowSigSet g) i ↦ repRow (x i))
    (fun (y : Fin n → colSigSet g) i ↦ repCol (y i))

private theorem rank_communicationMatrix_dedupGadget_le (R : Type*) [Field R] {X Y : Type*}
    [Fintype X] [Fintype Y] (g : X → Y → Bool) :
    (communicationMatrix R (dedupGadget g)).rank ≤ (communicationMatrix R g).rank := by
  have h := rank_pullback_le R (communicationMatrix R g) (repRow (g := g)) (repCol (g := g))
  have heq : (Matrix.of fun rx cy ↦ communicationMatrix R g (repRow rx) (repCol cy)) =
      communicationMatrix R (dedupGadget g) := by
    ext rx cy; rfl
  rwa [heq] at h

private theorem card_rowSigSet_le_two_pow_rank (R : Type*) [Field R] {X Y : Type*}
    [Fintype X] [Fintype Y] (g : X → Y → Bool) :
    Fintype.card (rowSigSet g) ≤ 2 ^ (communicationMatrix R (dedupGadget g)).rank := by
  classical
  have hinj : Function.Injective (dedupGadget g) := by
    intro rx₁ rx₂ h
    apply Subtype.ext
    funext y
    rw [← dedupGadget_eval_eq g rx₁ y, ← dedupGadget_eval_eq g rx₂ y, h]
  have h := card_image_le_two_pow_rank R (dedupGadget g)
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ] at h

private theorem card_colSigSet_le_two_pow_rank (R : Type*) [Field R] {X Y : Type*}
    [Fintype X] [Fintype Y] (g : X → Y → Bool) :
    Fintype.card (colSigSet g) ≤ 2 ^ (communicationMatrix R (dedupGadget g)).rank := by
  classical
  let gT : colSigSet g → rowSigSet g → Bool := fun cy rx ↦ dedupGadget g rx cy
  have hinj : Function.Injective gT := by
    intro cy₁ cy₂ h
    apply Subtype.ext
    funext rx
    rw [← congrFun (repCol_spec cy₁) rx, ← congrFun (repCol_spec cy₂) rx]
    have hspec := repRow_spec rx
    calc
      rx.1 (repCol cy₁) = g (repRow rx) (repCol cy₁) := (congrFun hspec _).symm
      _ = gT cy₁ rx := rfl
      _ = gT cy₂ rx := congrFun h rx
      _ = g (repRow rx) (repCol cy₂) := rfl
      _ = rx.1 (repCol cy₂) := congrFun hspec _
  have h := card_image_le_two_pow_rank R gT
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at h
  have hrk : (communicationMatrix R gT).rank = (communicationMatrix R (dedupGadget g)).rank := by
    have hT : communicationMatrix R gT = (communicationMatrix R (dedupGadget g))ᵀ := by
      ext cy rx; rfl
    rw [hT, Matrix.rank_transpose]
  rwa [hrk] at h

private theorem nonempty_of_rank_pos {R X Y : Type*} [Field R] [Fintype Y]
    {g : X → Y → Bool} (hr : 1 ≤ (communicationMatrix R g).rank) :
    Nonempty X ∧ Nonempty Y := by
  constructor
  · by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hr0 : (communicationMatrix R g).rank = 0 := by
      rw [Matrix.rank]
      have hbot : LinearMap.range (communicationMatrix R g).mulVecLin = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro v ⟨_, rfl⟩
        ext x
        exact (hemp.false x).elim
      rw [hbot, finrank_bot]
    omega
  · by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hr0 : (communicationMatrix R g).rank = 0 := by
      rw [Matrix.rank]
      have hbot : LinearMap.range (communicationMatrix R g).mulVecLin = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro v ⟨w, rfl⟩
        ext x
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun y _ ↦ (hemp.false y).elim
      rw [hbot, finrank_bot]
    omega

/-! ## 2. Recursive Protocol Construction (`build_submatrix_protocol`) -/

private theorem nat_choose_le_pow (n k : ℕ) : Nat.choose n k ≤ n ^ k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ]
      have h1 : Nat.choose n k ≤ n ^ k := ih k
      have h2 : Nat.choose n (k + 1) ≤ n ^ (k + 1) := ih (k + 1)
      have hpow1 : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
      have hpow2 : n ^ (k + 1) ≤ n * (n + 1) ^ k := by
        rw [Nat.pow_succ']
        exact Nat.mul_le_mul_left n hpow1
      calc
        Nat.choose n k + Nat.choose n (k + 1) ≤ (n + 1) ^ k + n * (n + 1) ^ k :=
          Nat.add_le_add (h1.trans hpow1) (h2.trans hpow2)
        _ = (n + 1) * (n + 1) ^ k := by ring
        _ = (n + 1) ^ (k + 1) := by rw [Nat.pow_succ']

/-- Lift a deterministic protocol on a subtype rectangle `A × B` to `X × Y` preserving leaf
count. -/
private def liftSubProtocol {X Y Z : Type*} (A : Finset X) (B : Finset Y)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    Protocol A B Z → Protocol X Y Z
  | .output out => .output out
  | .alice send lo hi =>
    .alice (fun x ↦ if hx : x ∈ A then send ⟨x, hx⟩ else false)
      (liftSubProtocol A B lo) (liftSubProtocol A B hi)
  | .bob send lo hi =>
    .bob (fun y ↦ if hy : y ∈ B then send ⟨y, hy⟩ else false)
      (liftSubProtocol A B lo) (liftSubProtocol A B hi)

private theorem liftSubProtocol_leafCount {X Y Z : Type*} (A : Finset X) (B : Finset Y)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] (p : Protocol A B Z) :
    (liftSubProtocol A B p).leafCount = p.leafCount := by
  induction p with
  | output _ => rfl
  | alice _ lo hi ihlo ihhi => simp [liftSubProtocol, Protocol.leafCount_alice, ihlo, ihhi]
  | bob _ lo hi ihlo ihhi => simp [liftSubProtocol, Protocol.leafCount_bob, ihlo, ihhi]

private theorem liftSubProtocol_run {X Y Z : Type*} (A : Finset X) (B : Finset Y)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] (p : Protocol A B Z) (x : A) (y : B) :
    (liftSubProtocol A B p).run x.1 y.1 = p.run x y := by
  induction p with
  | output _ => rfl
  | alice send lo hi ihlo ihhi =>
    simp only [liftSubProtocol, Protocol.run_alice, dite_eq_left x.2]
    cases send x <;> simp [ihlo, ihhi]
  | bob send lo hi ihlo ihhi =>
    simp only [liftSubProtocol, Protocol.run_bob, dite_eq_left y.2]
    cases send y <;> simp [ihlo, ihhi]

private lemma exists_dense_subRect (R : Type*) [Field R] {n : ℕ} (f : BooleanFunction n)
    (hs_pos : 1 ≤ BitString.sensitivity f) {X' Y' : Type*} [Finite X'] [Fintype Y']
    (g' : X' → Y' → Bool)
    (Cover : Finset (Finset (Fin n → X') × Finset (Fin n → Y')))
    (hcov : ∀ x : Fin n → X', ∀ y : Fin n → Y', ∃ rect ∈ Cover, x ∈ rect.1 ∧ y ∈ rect.2)
    (hmono : ∀ rect ∈ Cover, IsMonoFinRect (composeGadget f g') rect.1 rect.2)
    (T : ℝ) (hCover_le : (Cover.card : ℝ) ≤ (2 : ℝ) ^ T)
    (A : Finset X') (B : Finset Y') (hAne : A.Nonempty) (hBne : B.Nonempty) :
    let s := BitString.sensitivity f
    let r := max 1 (communicationMatrix R g').rank
    let δ := (2 : ℝ) ^ (-(2 * T / (s : ℝ))) / (4 * (r : ℝ)) ^ 2
    ∃ (Rx : Finset X') (Ry : Finset Y'),
      Rx ⊆ A ∧ Ry ⊆ B ∧ Rx.Nonempty ∧ Ry.Nonempty ∧ IsMonoFinRect g' Rx Ry ∧
      δ * ((A.card : ℝ) * (B.card : ℝ)) ≤ (Rx.card : ℝ) * (Ry.card : ℝ) := by
  classical
  let := Fintype.ofFinite X'
  intro s r δ
  have hs_pos' : 0 < s := hs_pos
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (le_max_left 1 _ : 1 ≤ r)
  let instNonA : Nonempty A := ⟨⟨hAne.choose, hAne.choose_spec⟩⟩
  let instNonB : Nonempty B := ⟨⟨hBne.choose, hBne.choose_spec⟩⟩
  let gSub : A → B → Bool := fun x y ↦ g' x.1 y.1
  let pullSub : Finset (Fin n → X') × Finset (Fin n → Y') →
      Finset (Fin n → A) × Finset (Fin n → B) := fun rect ↦
    (Finset.univ.filter (fun u ↦ (fun i ↦ (u i).1) ∈ rect.1),
     Finset.univ.filter (fun v ↦ (fun i ↦ (v i).1) ∈ rect.2))
  let CoverSub := Cover.image pullSub
  have hCoverSub_le : (CoverSub.card : ℝ) ≤ (2 : ℝ) ^ T :=
    (by exact_mod_cast Finset.card_image_le : (CoverSub.card : ℝ) ≤ (Cover.card : ℝ)).trans
      hCover_le
  have hCoverSub_cov : ∀ u : Fin n → A, ∀ v : Fin n → B,
      ∃ rectS ∈ CoverSub, u ∈ rectS.1 ∧ v ∈ rectS.2 := by
    intro u v
    obtain ⟨rect, hrect, hu, hv⟩ := hcov (fun i ↦ (u i).1) (fun i ↦ (v i).1)
    exact ⟨pullSub rect, Finset.mem_image_of_mem pullSub hrect,
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  have hCoverSub_mono : ∀ rectS ∈ CoverSub,
      IsMonoFinRect (composeGadget f gSub) rectS.1 rectS.2 := by
    intro rectS hrectS
    rcases Finset.mem_image.mp hrectS with ⟨rect, hrect, rfl⟩
    obtain ⟨c, hc⟩ := hmono rect hrect
    refine ⟨c, fun u hu v hv ↦ ?_⟩
    exact hc (fun i ↦ (u i).1) (Finset.mem_filter.mp hu).2
      (fun i ↦ (v i).1) (Finset.mem_filter.mp hv).2
  obtain ⟨Rx₀, Ry₀, hRx₀_ne, hRy₀_ne, hMonoSub, hDense⟩ :=
    @dense_monochromatic_rectangle_mul R _ n f hs_pos A B _ _ instNonA instNonB
      gSub CoverSub hCoverSub_cov hCoverSub_mono
  let Rx : Finset X' := Rx₀.image Subtype.val
  let Ry : Finset Y' := Ry₀.image Subtype.val
  have hRx_sub : Rx ⊆ A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨x', _, rfl⟩
    exact x'.2
  have hRy_sub : Ry ⊆ B := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨y', _, rfl⟩
    exact y'.2
  have hRx_card : Rx.card = Rx₀.card :=
    Finset.card_image_of_injective Rx₀ Subtype.val_injective
  have hRy_card : Ry.card = Ry₀.card :=
    Finset.card_image_of_injective Ry₀ Subtype.val_injective
  have hRx_ne : Rx.Nonempty := Finset.card_pos.mp (hRx_card ▸ hRx₀_ne.card_pos)
  have hRy_ne : Ry.Nonempty := Finset.card_pos.mp (hRy_card ▸ hRy₀_ne.card_pos)
  have hMono : IsMonoFinRect g' Rx Ry := by
    obtain ⟨c, hc⟩ := hMonoSub
    refine ⟨c, fun x hx y hy ↦ ?_⟩
    rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
    exact hc x' hx' y' hy'
  refine ⟨Rx, Ry, hRx_sub, hRy_sub, hRx_ne, hRy_ne, hMono, ?_⟩
  have hr_sub_le : max 1 (communicationMatrix R gSub).rank ≤ r :=
    max_le_max_left 1 (subRank_le_rank R g' A B)
  have hAcard : Fintype.card A = A.card := Fintype.card_coe A
  have hBcard : Fintype.card B = B.card := Fintype.card_coe B
  rw [hAcard, hBcard] at hDense
  have hCov2 : (CoverSub.card : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * T) := by
    have h1 : (CoverSub.card : ℝ) ^ 2 ≤ ((2 : ℝ) ^ T) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hCoverSub_le 2
    have h2 : ((2 : ℝ) ^ T) ^ 2 = (2 : ℝ) ^ (2 * T) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ T) 2, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    exact h1.trans_eq h2
  have hr_sub_r : (max 1 ((communicationMatrix R gSub).rank : ℝ)) ≤ (r : ℝ) := by
    have : (max 1 (communicationMatrix R gSub).rank : ℕ) ≤ r := hr_sub_le
    have hcast : ((max 1 (communicationMatrix R gSub).rank : ℕ) : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast this
    simpa using hcast
  have hDense_r : ((A.card : ℝ) * (B.card : ℝ)) ^ s ≤
      (2 : ℝ) ^ (2 * T) * ((4 * (r : ℝ)) ^ 2 * (Rx.card : ℝ) * (Ry.card : ℝ)) ^ s := by
    have h4sub_nn : 0 ≤ (4 * max 1 ((communicationMatrix R gSub).rank : ℝ)) ^ 2 *
        (Rx₀.card : ℝ) * (Ry₀.card : ℝ) := by positivity
    refine hDense.trans (mul_le_mul hCov2 (pow_le_pow_left₀ h4sub_nn ?_ s)
      (pow_nonneg h4sub_nn s) (Real.rpow_nonneg (by norm_num) _))
    rw [hRx_card, hRy_card]
    have h4le : (4 * (max 1 ((communicationMatrix R gSub).rank : ℝ))) ^ 2 ≤
        (4 * (r : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have hR0 : (0 : ℝ) ≤ (Rx₀.card : ℝ) * (Ry₀.card : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc
      (4 * max 1 ((communicationMatrix R gSub).rank : ℝ)) ^ 2 *
          (Rx₀.card : ℝ) * (Ry₀.card : ℝ)
        = (4 * max 1 ((communicationMatrix R gSub).rank : ℝ)) ^ 2 *
            ((Rx₀.card : ℝ) * (Ry₀.card : ℝ)) := by ring
      _ ≤ (4 * (r : ℝ)) ^ 2 * ((Rx₀.card : ℝ) * (Ry₀.card : ℝ)) :=
          mul_le_mul_of_nonneg_right h4le hR0
      _ = (4 * (r : ℝ)) ^ 2 * (Rx₀.card : ℝ) * (Ry₀.card : ℝ) := by ring
  have h2T_pow : (2 : ℝ) ^ (2 * T) = ((2 : ℝ) ^ (2 * T / (s : ℝ))) ^ s := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 * T / (s : ℝ))) s,
      ← Real.rpow_mul (by norm_num)]
    have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast hs_pos'.ne'
    rw [div_mul_cancel₀ _ hs_ne]
  have hpow_main : (δ * ((A.card : ℝ) * (B.card : ℝ))) ^ s ≤
      ((Rx.card : ℝ) * (Ry.card : ℝ)) ^ s := by
    have h2T_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * T) := Real.rpow_pos_of_pos (by norm_num) _
    have h4r_pos : (0 : ℝ) < (4 * (r : ℝ)) ^ 2 := pow_pos (mul_pos (by norm_num) hr_pos) 2
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * T) * ((4 * (r : ℝ)) ^ 2) ^ s :=
      mul_pos h2T_pos (pow_pos h4r_pos s)
    have hδ_pow : δ ^ s = 1 / ((2 : ℝ) ^ (2 * T) * ((4 * (r : ℝ)) ^ 2) ^ s) := by
      dsimp [δ]
      rw [div_pow, h2T_pow]
      have hinv : ((2 : ℝ) ^ (-(2 * T / (s : ℝ)))) ^ s =
          1 / ((2 : ℝ) ^ (2 * T / (s : ℝ))) ^ s := by
        rw [Real.rpow_neg (by norm_num), ← one_div, one_div_pow]
      rw [hinv, one_div]
      ring
    rw [mul_pow, hδ_pow]
    calc
      (1 / ((2 : ℝ) ^ (2 * T) * ((4 * (r : ℝ)) ^ 2) ^ s)) *
          ((A.card : ℝ) * (B.card : ℝ)) ^ s
        ≤ (1 / ((2 : ℝ) ^ (2 * T) * ((4 * (r : ℝ)) ^ 2) ^ s)) *
            ((2 : ℝ) ^ (2 * T) * ((4 * (r : ℝ)) ^ 2 *
              ((Rx.card : ℝ) * (Ry.card : ℝ))) ^ s) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hden_pos.le)
          rw [← mul_assoc ((4 * (r : ℝ)) ^ 2)]
          exact hDense_r
      _ = ((Rx.card : ℝ) * (Ry.card : ℝ)) ^ s := by
          have hfac : ((4 * (r : ℝ)) ^ 2 * ((Rx.card : ℝ) * (Ry.card : ℝ))) ^ s =
              ((4 * (r : ℝ)) ^ 2) ^ s * ((Rx.card : ℝ) * (Ry.card : ℝ)) ^ s :=
            mul_pow _ _ s
          rw [hfac]
          field_simp [hden_pos.ne']
  exact le_of_pow_le_pow_left₀ hs_pos'.ne'
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hpow_main

/-- Pure `ℕ`-fuel recursive protocol construction for Section 4 of `arXiv:2503.24351` over any
field `R` and any real cover bound `|Cover| ≤ 2 ^ T` (`0 ≤ T`). -/
theorem build_submatrix_protocol (R : Type*) [Field R] {n : ℕ} (f : BooleanFunction n)
    (hs_pos : 1 ≤ BitString.sensitivity f) {X' Y' : Type*} [Finite X'] [Fintype Y']
    (g' : X' → Y' → Bool)
    (Cover : Finset (Finset (Fin n → X') × Finset (Fin n → Y')))
    (hcov : ∀ x : Fin n → X', ∀ y : Fin n → Y', ∃ rect ∈ Cover, x ∈ rect.1 ∧ y ∈ rect.2)
    (hmono : ∀ rect ∈ Cover, IsMonoFinRect (composeGadget f g') rect.1 rect.2)
    (T : ℝ) (hT_nn : 0 ≤ T) (hCover_le : (Cover.card : ℝ) ≤ (2 : ℝ) ^ T) :
    let s := BitString.sensitivity f
    let r := max 1 (communicationMatrix R g').rank
    let δ := (2 : ℝ) ^ (-(2 * T / (s : ℝ))) / (4 * (r : ℝ)) ^ 2
    ∀ (k a b : ℕ), a + b = k →
      ∀ (A : Finset X') (B : Finset Y'), A.Nonempty → B.Nonempty →
        ((4 / 5 : ℝ) ^ a * (subRank R g' A B : ℝ) < 5) →
        ((1 - δ) ^ b * ((A.card : ℝ) * (B.card : ℝ)) < 2) →
        ∃ p : Protocol X' Y' Bool,
          p.leafCount ≤ 32 * Nat.choose (a + b) a ∧
          ∀ x ∈ A, ∀ y ∈ B, p.run x y = g' x y := by
  classical
  let := Fintype.ofFinite X'
  intro s r δ k
  have hr_pos : 1 ≤ r := le_max_left 1 _
  have hδ_le_one : δ ≤ 1 := by
    have hpow_le : (2 : ℝ) ^ (-(2 * T / (s : ℝ))) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
      have hs_r : (0 : ℝ) ≤ s := Nat.cast_nonneg _
      exact neg_nonpos.mpr (div_nonneg (mul_nonneg (by norm_num) hT_nn) hs_r)
    have hr_r : (1 : ℝ) ≤ r := by exact_mod_cast hr_pos
    have hden : (16 : ℝ) ≤ (4 * (r : ℝ)) ^ 2 := by nlinarith
    dsimp [δ]
    rw [div_le_one (by linarith)]
    linarith
  have h1mδ_nonneg : 0 ≤ 1 - δ := by linarith
  induction k with
  | zero =>
    intro a b hab A B hAne hBne ha_inv hb_inv
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0
    simp only [pow_zero, one_mul, Nat.add_zero, Nat.choose_self, mul_one] at ha_inv hb_inv ⊢
    have hAB1 : A.card * B.card ≤ 1 := by
      have hlt : ((A.card * B.card : ℕ) : ℝ) < (2 : ℝ) := by push_cast; exact hb_inv
      have hnat : A.card * B.card < 2 := by exact_mod_cast hlt
      omega
    have hA1 : A.card = 1 := by
      have := hAne.card_pos; have := hBne.card_pos; nlinarith
    have hB1 : B.card = 1 := by
      have := hAne.card_pos; have := hBne.card_pos; nlinarith
    obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hA1
    obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp hB1
    refine ⟨.output (g' x₀ y₀), by simp [Protocol.leafCount_output], ?_⟩
    intro x hx y hy
    rw [hx₀, Finset.mem_singleton] at hx
    rw [hy₀, Finset.mem_singleton] at hy
    subst hx hy
    rfl
  | succ k ih =>
    intro a b hab A B hAne hBne ha_inv hb_inv
    by_cases hrk4 : subRank R g' A B ≤ 4
    · have hcc_enat : Protocol.ecomplexityFun (fun (x : A) (y : B) ↦ g' x.1 y.1) ≤ (5 : ℕ) := by
        have h := ecomplexityFun_le_rank_add_one R (fun (x : A) (y : B) ↦ g' x.1 y.1)
        exact h.trans (by exact_mod_cast Nat.add_le_add_right hrk4 1)
      have hcc : (Protocol.ecomplexityFun (fun (x : A) (y : B) ↦ g' x.1 y.1)).toNat ≤ 5 := by
        rw [← ENat.natCast_toNat (ecomplexityFun_ne_top _)] at hcc_enat
        exact Nat.cast_le.mp hcc_enat
      obtain ⟨psub, hpsub_run, hpsub_depth⟩ :=
        exists_protocol_depth_eq_toNat (fun (x : A) (y : B) ↦ g' x.1 y.1)
      refine ⟨liftSubProtocol A B psub, ?_, ?_⟩
      · have hleaves : (liftSubProtocol A B psub).leafCount ≤ 32 := by
          rw [liftSubProtocol_leafCount]
          calc
            psub.leafCount ≤ 2 ^ psub.depth := psub.leafCount_le_two_pow_depth
            _ ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (le_trans hpsub_depth.le hcc)
            _ = 32 := by norm_num
        have hchoose_pos : 1 ≤ Nat.choose (a + b) a :=
          Nat.choose_pos (Nat.le_add_right a b)
        calc
          (liftSubProtocol A B psub).leafCount ≤ 32 := hleaves
          _ = 32 * 1 := by ring
          _ ≤ 32 * Nat.choose (a + b) a := Nat.mul_le_mul_left 32 hchoose_pos
      · intro x hx y hy
        have hev := liftSubProtocol_run A B psub ⟨x, hx⟩ ⟨y, hy⟩
        rw [hpsub_run] at hev
        exact hev
    · have hrk5 : 5 ≤ subRank R g' A B := by omega
      by_cases hAB1 : A.card * B.card ≤ 1
      · have hA1 : A.card = 1 := by
          have := hAne.card_pos; have := hBne.card_pos; nlinarith
        have hB1 : B.card = 1 := by
          have := hAne.card_pos; have := hBne.card_pos; nlinarith
        obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hA1
        obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp hB1
        have hchoose_pos : 1 ≤ Nat.choose (a + b) a := Nat.choose_pos (Nat.le_add_right a b)
        refine ⟨.output (g' x₀ y₀), ?_, ?_⟩
        · have h1le : 1 ≤ 32 * Nat.choose (a + b) a := by nlinarith
          simpa [Protocol.leafCount_output] using h1le
        · intro x hx y hy
          rw [hx₀, Finset.mem_singleton] at hx
          rw [hy₀, Finset.mem_singleton] at hy
          subst hx hy
          rfl
      · have hAB2 : 2 ≤ A.card * B.card := by omega
        have ha_pos : 1 ≤ a := by
          by_contra ha0
          have ha_eq : a = 0 := by omega
          rw [ha_eq, pow_zero, one_mul] at ha_inv
          have h5_r : (5 : ℝ) ≤ (subRank R g' A B : ℝ) := by exact_mod_cast hrk5
          linarith
        have hb_pos : 1 ≤ b := by
          by_contra hb0
          have hb_eq : b = 0 := by omega
          rw [hb_eq, pow_zero, one_mul] at hb_inv
          have h2_r : (2 : ℝ) ≤ ((A.card * B.card : ℕ) : ℝ) := by exact_mod_cast hAB2
          push_cast at h2_r
          linarith
        obtain ⟨Rx, Ry, hRx_sub, hRy_sub, hRx_ne, hRy_ne, hMono, hDense_mul⟩ :=
          exists_dense_subRect R f hs_pos g' Cover hcov hmono T hCover_le A B hAne hBne
        have hdec := rank_decrement_of_monoRect R g' hRx_sub hRy_sub hMono
        have h45_nn : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ (a - 1) := pow_nonneg (by norm_num) _
        have h45a_nn : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ a := pow_nonneg (by norm_num) _
        have ha_sub_step : ∀ m' : ℕ, 2 * m' ≤ subRank R g' A B + 3 →
            (4 / 5 : ℝ) ^ (a - 1) * (m' : ℝ) < 5 := by
          intro m' hm'
          have h5m : 5 * (m' : ℝ) ≤ 4 * (subRank R g' A B : ℝ) := by
            have hnat : 5 * m' ≤ 4 * subRank R g' A B := by omega
            exact_mod_cast hnat
          have hm'_le : (m' : ℝ) ≤ (4 / 5 : ℝ) * (subRank R g' A B : ℝ) := by linarith
          calc
            (4 / 5 : ℝ) ^ (a - 1) * (m' : ℝ)
              ≤ (4 / 5 : ℝ) ^ (a - 1) * ((4 / 5 : ℝ) * (subRank R g' A B : ℝ)) :=
                mul_le_mul_of_nonneg_left hm'_le h45_nn
            _ = (4 / 5 : ℝ) ^ a * (subRank R g' A B : ℝ) := by
                have hpow_a : (4 / 5 : ℝ) ^ a = (4 / 5 : ℝ) ^ (a - 1) * (4 / 5 : ℝ) := by
                  conv_lhs => rw [← Nat.sub_add_cancel ha_pos, pow_succ]
                rw [hpow_a]; ring
            _ < 5 := ha_inv
        have hchoose_step : Nat.choose ((a - 1) + b) (a - 1) + Nat.choose (a + (b - 1)) a =
            Nat.choose (a + b) a := by
          have h1 : (a - 1) + b = a + b - 1 := by omega
          have h2 : a + (b - 1) = a + b - 1 := by omega
          have hsum_eq : (a + b - 1) + 1 = a + b := by omega
          have ha_eq : (a - 1) + 1 = a := by omega
          rw [h1, h2]
          calc
            Nat.choose (a + b - 1) (a - 1) + Nat.choose (a + b - 1) a
              = Nat.choose (a + b - 1) (a - 1) + Nat.choose (a + b - 1) ((a - 1) + 1) := by
                rw [ha_eq]
            _ = Nat.choose ((a + b - 1) + 1) ((a - 1) + 1) :=
                (Nat.choose_succ_succ (a + b - 1) (a - 1)).symm
            _ = Nat.choose (a + b) a := by rw [hsum_eq, ha_eq]
        have hb_pow : (1 - δ) ^ b = (1 - δ) ^ (b - 1) * (1 - δ) := by
          conv_lhs => rw [← Nat.sub_add_cancel hb_pos, pow_succ]
        by_cases hbranch : subRank R g' Rx B ≤ subRank R g' A Ry
        · have h2m : 2 * subRank R g' Rx B ≤ subRank R g' A B + 3 := by omega
          have hP1_inv_a : (4 / 5 : ℝ) ^ (a - 1) * (subRank R g' Rx B : ℝ) < 5 :=
            ha_sub_step _ h2m
          have hP1_inv_b : (1 - δ) ^ b * ((Rx.card : ℝ) * (B.card : ℝ)) < 2 := by
            have hRx_le : Rx.card ≤ A.card := Finset.card_le_card hRx_sub
            have hle : (Rx.card : ℝ) * (B.card : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hRx_le) (Nat.cast_nonneg _)
            exact (mul_le_mul_of_nonneg_left hle (pow_nonneg h1mδ_nonneg b)).trans_lt hb_inv
          obtain ⟨P1, hP1_leaves, hP1_run⟩ :=
            ih (a - 1) b (by omega) Rx B hRx_ne hBne hP1_inv_a hP1_inv_b
          by_cases hrem : (A \ Rx).Nonempty
          · have hA_split : (A \ Rx).card + Rx.card = A.card :=
              Finset.card_sdiff_add_card_eq_card hRx_sub
            have hRy_le_B : (Ry.card : ℝ) ≤ (B.card : ℝ) := by
              exact_mod_cast Finset.card_le_card hRy_sub
            have hrem_size : ((A \ Rx).card : ℝ) * (B.card : ℝ) ≤
                (1 - δ) * ((A.card : ℝ) * (B.card : ℝ)) := by
              have hcast : ((A \ Rx).card : ℝ) + (Rx.card : ℝ) = (A.card : ℝ) := by
                exact_mod_cast hA_split
              have hsub_eq : ((A \ Rx).card : ℝ) * (B.card : ℝ) =
                  (A.card : ℝ) * (B.card : ℝ) - (Rx.card : ℝ) * (B.card : ℝ) := by
                rw [← hcast]; ring
              have hRxB : δ * ((A.card : ℝ) * (B.card : ℝ)) ≤ (Rx.card : ℝ) * (B.card : ℝ) :=
                hDense_mul.trans (mul_le_mul_of_nonneg_left hRy_le_B (Nat.cast_nonneg _))
              linarith
            have hP2_inv_a : (4 / 5 : ℝ) ^ a * (subRank R g' (A \ Rx) B : ℝ) < 5 := by
              have hrk_le : subRank R g' (A \ Rx) B ≤ subRank R g' A B :=
                subRank_le_of_subset R g' Finset.sdiff_subset Finset.Subset.rfl
              exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hrk_le) h45a_nn).trans_lt ha_inv
            have hP2_inv_b : (1 - δ) ^ (b - 1) * (((A \ Rx).card : ℝ) * (B.card : ℝ)) < 2 := by
              calc
                (1 - δ) ^ (b - 1) * (((A \ Rx).card : ℝ) * (B.card : ℝ))
                  ≤ (1 - δ) ^ (b - 1) * ((1 - δ) * ((A.card : ℝ) * (B.card : ℝ))) :=
                    mul_le_mul_of_nonneg_left hrem_size (pow_nonneg h1mδ_nonneg _)
                _ = (1 - δ) ^ b * ((A.card : ℝ) * (B.card : ℝ)) := by rw [hb_pow]; ring
                _ < 2 := hb_inv
            obtain ⟨P2, hP2_leaves, hP2_run⟩ :=
              ih a (b - 1) (by omega) (A \ Rx) B hrem hBne hP2_inv_a hP2_inv_b
            refine ⟨.alice (fun x ↦ decide (x ∈ Rx)) P2 P1, ?_, ?_⟩
            · simp only [Protocol.leafCount_alice]
              calc
                P2.leafCount + P1.leafCount ≤
                    32 * Nat.choose (a + (b - 1)) a + 32 * Nat.choose ((a - 1) + b) (a - 1) :=
                  Nat.add_le_add hP2_leaves hP1_leaves
                _ = 32 * (Nat.choose ((a - 1) + b) (a - 1) + Nat.choose (a + (b - 1)) a) := by ring
                _ = 32 * Nat.choose (a + b) a := by rw [hchoose_step]
            · intro x hx y hy
              simp only [Protocol.run_alice]
              by_cases hxRx : x ∈ Rx
              · simp [hxRx, hP1_run x hxRx y hy]
              · have hx_rem : x ∈ A \ Rx := Finset.mem_sdiff.mpr ⟨hx, hxRx⟩
                simp [hxRx, hP2_run x hx_rem y hy]
          · have hA_sub_Rx : A ⊆ Rx := Finset.sdiff_eq_empty_iff_subset.mp
              (Finset.not_nonempty_iff_eq_empty.mp hrem)
            refine ⟨P1, hP1_leaves.trans ?_, fun x hx y hy ↦ hP1_run x (hA_sub_Rx hx) y hy⟩
            refine Nat.mul_le_mul_left 32 ?_
            rw [← hchoose_step]
            exact Nat.le_add_right _ _
        · have h2m : 2 * subRank R g' A Ry ≤ subRank R g' A B + 3 := by omega
          have hP1_inv_a : (4 / 5 : ℝ) ^ (a - 1) * (subRank R g' A Ry : ℝ) < 5 :=
            ha_sub_step _ h2m
          have hP1_inv_b : (1 - δ) ^ b * ((A.card : ℝ) * (Ry.card : ℝ)) < 2 := by
            have hRy_le : Ry.card ≤ B.card := Finset.card_le_card hRy_sub
            have hle : (A.card : ℝ) * (Ry.card : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hRy_le) (Nat.cast_nonneg _)
            exact (mul_le_mul_of_nonneg_left hle (pow_nonneg h1mδ_nonneg b)).trans_lt hb_inv
          obtain ⟨P1, hP1_leaves, hP1_run⟩ :=
            ih (a - 1) b (by omega) A Ry hAne hRy_ne hP1_inv_a hP1_inv_b
          by_cases hrem : (B \ Ry).Nonempty
          · have hB_split : (B \ Ry).card + Ry.card = B.card :=
              Finset.card_sdiff_add_card_eq_card hRy_sub
            have hRx_le_A : (Rx.card : ℝ) ≤ (A.card : ℝ) := by
              exact_mod_cast Finset.card_le_card hRx_sub
            have hrem_size : (A.card : ℝ) * ((B \ Ry).card : ℝ) ≤
                (1 - δ) * ((A.card : ℝ) * (B.card : ℝ)) := by
              have hcast : ((B \ Ry).card : ℝ) + (Ry.card : ℝ) = (B.card : ℝ) := by
                exact_mod_cast hB_split
              have hsub_eq : (A.card : ℝ) * ((B \ Ry).card : ℝ) =
                  (A.card : ℝ) * (B.card : ℝ) - (A.card : ℝ) * (Ry.card : ℝ) := by
                rw [← hcast]; ring
              have hARy : δ * ((A.card : ℝ) * (B.card : ℝ)) ≤ (A.card : ℝ) * (Ry.card : ℝ) :=
                hDense_mul.trans (mul_le_mul_of_nonneg_right hRx_le_A (Nat.cast_nonneg _))
              linarith
            have hP2_inv_a : (4 / 5 : ℝ) ^ a * (subRank R g' A (B \ Ry) : ℝ) < 5 := by
              have hrk_le : subRank R g' A (B \ Ry) ≤ subRank R g' A B :=
                subRank_le_of_subset R g' Finset.Subset.rfl Finset.sdiff_subset
              exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hrk_le) h45a_nn).trans_lt ha_inv
            have hP2_inv_b : (1 - δ) ^ (b - 1) * ((A.card : ℝ) * ((B \ Ry).card : ℝ)) < 2 := by
              calc
                (1 - δ) ^ (b - 1) * ((A.card : ℝ) * ((B \ Ry).card : ℝ))
                  ≤ (1 - δ) ^ (b - 1) * ((1 - δ) * ((A.card : ℝ) * (B.card : ℝ))) :=
                    mul_le_mul_of_nonneg_left hrem_size (pow_nonneg h1mδ_nonneg _)
                _ = (1 - δ) ^ b * ((A.card : ℝ) * (B.card : ℝ)) := by rw [hb_pow]; ring
                _ < 2 := hb_inv
            obtain ⟨P2, hP2_leaves, hP2_run⟩ :=
              ih a (b - 1) (by omega) A (B \ Ry) hAne hrem hP2_inv_a hP2_inv_b
            refine ⟨.bob (fun y ↦ decide (y ∈ Ry)) P2 P1, ?_, ?_⟩
            · simp only [Protocol.leafCount_bob]
              calc
                P2.leafCount + P1.leafCount ≤
                    32 * Nat.choose (a + (b - 1)) a + 32 * Nat.choose ((a - 1) + b) (a - 1) :=
                  Nat.add_le_add hP2_leaves hP1_leaves
                _ = 32 * (Nat.choose ((a - 1) + b) (a - 1) + Nat.choose (a + (b - 1)) a) := by ring
                _ = 32 * Nat.choose (a + b) a := by rw [hchoose_step]
            · intro x hx y hy
              simp only [Protocol.run_bob]
              by_cases hyRy : y ∈ Ry
              · simp [hyRy, hP1_run x hx y hyRy]
              · have hy_rem : y ∈ B \ Ry := Finset.mem_sdiff.mpr ⟨hy, hyRy⟩
                simp [hyRy, hP2_run x hx y hy_rem]
          · have hB_sub_Ry : B ⊆ Ry := Finset.sdiff_eq_empty_iff_subset.mp
              (Finset.not_nonempty_iff_eq_empty.mp hrem)
            refine ⟨P1, hP1_leaves.trans ?_, fun x hx y hy ↦ hP1_run x hx y (hB_sub_Ry hy)⟩
            refine Nat.mul_le_mul_left 32 ?_
            rw [← hchoose_step]
            exact Nat.le_add_right _ _

/-! ## 3. Theorem 1 (`thm:main`) and Theorem 2 (`thm:xor-lemma`) -/

private lemma ceil_logb_two_B_le {r r' s : ℕ} {T : ℝ} (hr2 : 2 ≤ r) (hr'1 : 1 ≤ r')
    (hr'le : r' ≤ r) (hT_nn : 0 ≤ T) :
    let B₀ : ℝ := (2 * (r : ℝ) + 1) * (4 * (r' : ℝ)) ^ 2 * (2 : ℝ) ^ (2 * T / (s : ℝ))
    (Nat.ceil (Real.logb 2 (2 * B₀)) : ℝ) ≤ 11 * Real.logb 2 (r : ℝ) + 2 * T / (s : ℝ) := by
  intro B₀
  have hr_r : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have hr'_r : (1 : ℝ) ≤ r' := by exact_mod_cast hr'1
  have hr'_le_r : (r' : ℝ) ≤ r := by exact_mod_cast hr'le
  have hL_ge1 : (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hr_r
  have h2r1_pos : (0 : ℝ) < 2 * (r : ℝ) + 1 := by linarith
  have h4r'_pos : (0 : ℝ) < 4 * (r' : ℝ) := by linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * T / (s : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * T / (s : ℝ)) :=
    Real.one_le_rpow (by norm_num) (div_nonneg (mul_nonneg (by norm_num) hT_nn) (Nat.cast_nonneg s))
  have h2B_ge1 : (1 : ℝ) ≤ 2 * B₀ := by
    have h4sq : (16 : ℝ) ≤ (4 * (r' : ℝ)) ^ 2 := by nlinarith
    have hprod : (5 : ℝ) * 16 ≤ (2 * (r : ℝ) + 1) * (4 * (r' : ℝ)) ^ 2 := by nlinarith
    have hB_ge : (80 : ℝ) ≤ B₀ := by
      calc
        (80 : ℝ) = (5 * 16) * 1 := by norm_num
        _ ≤ (2 * (r : ℝ) + 1) * (4 * (r' : ℝ)) ^ 2 * (2 : ℝ) ^ (2 * T / (s : ℝ)) :=
          mul_le_mul hprod hpow_ge1 zero_le_one (by linarith)
    linarith
  have hlog_nonneg : 0 ≤ Real.logb 2 (2 * B₀) := Real.logb_nonneg (by norm_num) h2B_ge1
  have hceil_lt := Nat.ceil_lt_add_one hlog_nonneg
  have hsq : (4 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have h2r1_le : 2 * (r : ℝ) + 1 ≤ (r : ℝ) ^ 3 := by
    calc
      2 * (r : ℝ) + 1 ≤ 4 * (r : ℝ) := by linarith
      _ ≤ (r : ℝ) ^ 2 * (r : ℝ) := mul_le_mul_of_nonneg_right hsq (by linarith)
      _ = (r : ℝ) ^ 3 := by ring
  have h4r_le : 4 * (r' : ℝ) ≤ (r : ℝ) ^ 3 := by
    calc
      4 * (r' : ℝ) ≤ 4 * (r : ℝ) := by linarith
      _ ≤ (r : ℝ) ^ 2 * (r : ℝ) := mul_le_mul_of_nonneg_right hsq (by linarith)
      _ = (r : ℝ) ^ 3 := by ring
  have h2B_eq : Real.logb 2 (2 * B₀) =
      1 + Real.logb 2 (2 * (r : ℝ) + 1) + 2 * Real.logb 2 (4 * (r' : ℝ)) +
        2 * T / (s : ℝ) := by
    have hmid_pos : (0 : ℝ) < (2 * (r : ℝ) + 1) * (4 * (r' : ℝ)) ^ 2 :=
      mul_pos h2r1_pos (pow_pos h4r'_pos 2)
    have hpre_pos : (0 : ℝ) < 2 * ((2 * (r : ℝ) + 1) * (4 * (r' : ℝ)) ^ 2) :=
      mul_pos (by norm_num) hmid_pos
    dsimp [B₀]
    rw [show 2 * ((2 * (r : ℝ) + 1) * (4 * (r' : ℝ)) ^ 2 * (2 : ℝ) ^ (2 * T / (s : ℝ))) =
        2 * ((2 * (r : ℝ) + 1) * (4 * (r' : ℝ)) ^ 2) * (2 : ℝ) ^ (2 * T / (s : ℝ)) by ring]
    rw [Real.logb_mul hpre_pos.ne' hpow_pos.ne',
      Real.logb_mul (by norm_num) hmid_pos.ne',
      Real.logb_mul h2r1_pos.ne' (pow_ne_zero 2 h4r'_pos.ne'),
      Real.logb_self_eq_one (by norm_num),
      Real.logb_pow,
      Real.logb_rpow (by norm_num) (by norm_num)]
    push_cast
    ring
  have hlog2r1 : Real.logb 2 (2 * (r : ℝ) + 1) ≤ 3 * Real.logb 2 (r : ℝ) := by
    calc
      Real.logb 2 (2 * (r : ℝ) + 1) ≤ Real.logb 2 ((r : ℝ) ^ 3) :=
        Real.logb_le_logb_of_le (by norm_num) h2r1_pos h2r1_le
      _ = 3 * Real.logb 2 (r : ℝ) := by rw [Real.logb_pow]; push_cast; ring
  have hlog4r' : Real.logb 2 (4 * (r' : ℝ)) ≤ 3 * Real.logb 2 (r : ℝ) := by
    calc
      Real.logb 2 (4 * (r' : ℝ)) ≤ Real.logb 2 ((r : ℝ) ^ 3) :=
        Real.logb_le_logb_of_le (by norm_num) h4r'_pos h4r_le
      _ = 3 * Real.logb 2 (r : ℝ) := by rw [Real.logb_pow]; push_cast; ring
  linarith

private lemma exp_shrink_card_lt_two {r r' s cX cY : ℕ} {T : ℝ} (hr'1 : 1 ≤ r')
    (hT_nn : 0 ≤ T) (hcX : cX ≤ 2 ^ r) (hcY : cY ≤ 2 ^ r) :
    let δ₀ : ℝ := (2 : ℝ) ^ (-(2 * T / (s : ℝ))) / (4 * (r' : ℝ)) ^ 2
    let B₀ : ℝ := (2 * (r : ℝ) + 1) * (4 * (r' : ℝ)) ^ 2 * (2 : ℝ) ^ (2 * T / (s : ℝ))
    (1 - δ₀) ^ (Nat.ceil B₀) * ((cX : ℝ) * (cY : ℝ)) < 2 := by
  intro δ₀ B₀
  have hr'r : (1 : ℝ) ≤ r' := by exact_mod_cast hr'1
  have h2ne : (2 : ℝ) ^ (2 * T / (s : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hδ₀_pos : 0 < δ₀ := div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by nlinarith)
  have hδ₀_le_1 : δ₀ ≤ 1 := by
    have hpow_le : (2 : ℝ) ^ (-(2 * T / (s : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (neg_nonpos.mpr (div_nonneg (mul_nonneg (by norm_num) hT_nn) (Nat.cast_nonneg s)))
    have h16 : (16 : ℝ) ≤ (4 * (r' : ℝ)) ^ 2 := by nlinarith
    dsimp [δ₀]; rw [div_le_one (by linarith)]; linarith
  have hδB_eq : δ₀ * B₀ = 2 * (r : ℝ) + 1 := by
    have hr'0 : (r' : ℝ) ≠ 0 := by linarith
    dsimp [δ₀, B₀]
    rw [Real.rpow_neg (by norm_num)]
    field_simp [h2ne, hr'0]
  have h1mδ_exp : (1 - δ₀) ^ (Nat.ceil B₀) ≤ Real.exp (-(2 * (r : ℝ) + 1)) := by
    have hbase : 1 - δ₀ ≤ Real.exp (-δ₀) := by linarith [Real.add_one_le_exp (-δ₀)]
    have hpow : (1 - δ₀) ^ (Nat.ceil B₀) ≤ (Real.exp (-δ₀)) ^ (Nat.ceil B₀) :=
      pow_le_pow_left₀ (by linarith) hbase _
    rw [← Real.exp_nat_mul] at hpow
    refine hpow.trans (Real.exp_le_exp.mpr ?_)
    have hmul : B₀ * δ₀ ≤ (Nat.ceil B₀ : ℝ) * δ₀ :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil B₀) hδ₀_pos.le
    linarith [hδB_eq]
  have hcard_prod : (cX : ℝ) * (cY : ℝ) ≤ (2 : ℝ) ^ (2 * r) := by
    have hmul : cX * cY ≤ 2 ^ (2 * r) := by
      calc
        cX * cY ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul hcX hcY
        _ = 2 ^ (r + r) := (pow_add 2 r r).symm
        _ = 2 ^ (2 * r) := by ring_nf
    exact_mod_cast hmul
  have h2exp : (2 : ℝ) ^ (2 * r) ≤ Real.exp (2 * (r : ℝ)) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow := pow_le_pow_left₀ (by norm_num) h2e (2 * r)
    rw [← Real.exp_nat_mul] at hpow
    simpa [Nat.cast_mul, mul_one] using hpow
  calc
    (1 - δ₀) ^ (Nat.ceil B₀) * ((cX : ℝ) * (cY : ℝ))
      ≤ Real.exp (-(2 * (r : ℝ) + 1)) * Real.exp (2 * (r : ℝ)) :=
        mul_le_mul h1mδ_exp (hcard_prod.trans h2exp)
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.exp_nonneg _)
    _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
    _ < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    _ = 1 := Real.exp_zero
    _ < 2 := by norm_num

/-- Upper-bound form of **Theorem 1** (`arXiv:2503.24351`) over any field `R` in terms of the
monochromatic cover number `C(f ∘ g)`:
`D(g) ≤ 64 · log₂ r · (log₂ C(f ∘ g) / s(f)) + 376 · (log₂ r)²` where `r = max 2 (rk_R g)`. -/
theorem sensitivity_lifting_upper_field (R : Type*) [Field R] {n : ℕ} (f : BooleanFunction n)
    (hs_pos : 1 ≤ BitString.sensitivity f) {X Y : Type*} [Finite X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (g : X → Y → Bool) :
    let r : ℕ := max 2 (communicationMatrix R g).rank
    ((Protocol.ecomplexityFun g).toNat : ℝ) ≤
      64 * Real.logb 2 (r : ℝ) *
          (Real.logb 2 ((monoCoverNumber (composeGadget f g)).toNat : ℝ) /
            (BitString.sensitivity f : ℝ)) +
        376 * (Real.logb 2 (r : ℝ)) ^ 2 := by
  classical
  let := Fintype.ofFinite X
  intro r
  let g' := dedupGadget g
  let s := BitString.sensitivity f
  let C : ℕ := (monoCoverNumber (composeGadget f g)).toNat
  have hC_ge1 : 1 ≤ C := by
    have h1 : (1 : ℕ∞) ≤ monoCoverNumber (composeGadget f g) :=
      one_le_monoCoverNumber (composeGadget f g)
    rw [← ENat.natCast_toNat (monoCoverNumber_ne_top _)] at h1
    exact Nat.cast_le.mp h1
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC_ge1
  let T : ℝ := Real.logb 2 (C : ℝ)
  have hT_nn : 0 ≤ T := Real.logb_nonneg (by norm_num) (by exact_mod_cast hC_ge1)
  have hr2 : 2 ≤ r := le_max_left 2 _
  have hrk_dedup : (communicationMatrix R g').rank ≤ r :=
    (rank_communicationMatrix_dedupGadget_le R g).trans (le_max_right 2 _)
  have hL_ge1 : (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hr2)
  have hr_pos : (0 : ℝ) < r := by positivity
  let kR : ℕ := Nat.ceil (Real.logb 2 (r : ℝ))
  have hkR_le_log : (kR : ℝ) ≤ 2 * Real.logb 2 (r : ℝ) := by
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have hlt := Nat.ceil_lt_add_one (Real.logb_nonneg (b := 2) (by norm_num) hr_ge1)
    dsimp [kR]
    linarith
  have hkR_le_r : kR ≤ r := by
    have hpow_strict : ∀ m : ℕ, 1 ≤ m → m ≤ 2 ^ (m - 1) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => norm_num
        | succ m' =>
          have ih' := ih (by omega)
          rw [Nat.succ_sub_one] at ih' ⊢
          rw [Nat.pow_succ]
          omega
    have hr_le_2pow : (r : ℝ) ≤ (2 : ℝ) ^ (r - 1) := by
      exact_mod_cast hpow_strict r (by omega)
    have hlog_le : Real.logb 2 (r : ℝ) ≤ (r : ℝ) := by
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hr_pos hr_le_2pow
      have h2r : Real.logb 2 ((2 : ℝ) ^ (r - 1)) = ((r - 1 : ℕ) : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      have hr1 : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      linarith
    exact Nat.ceil_le.mpr hlog_le
  let a₀ : ℕ := 4 * kR
  have ha₀_le_4r : a₀ ≤ 4 * r := Nat.mul_le_mul_left 4 hkR_le_r
  have ha₀_le_8L : (a₀ : ℝ) ≤ 8 * Real.logb 2 (r : ℝ) := by
    push_cast [a₀]; linarith
  have h2pow_kR : (r : ℝ) ≤ (2 : ℝ) ^ kR := by
    have hceil : Real.logb 2 (r : ℝ) ≤ (kR : ℝ) := Nat.le_ceil _
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hceil
    rw [Real.rpow_logb (by norm_num) (by norm_num) hr_pos, Real.rpow_natCast] at hpow
    exact hpow
  let r' := max 1 (communicationMatrix R g').rank
  have hr'1 : 1 ≤ r' := le_max_left 1 _
  have hr'le_r : r' ≤ r := max_le (by omega) hrk_dedup
  let B₀ : ℝ := (2 * (r : ℝ) + 1) * (4 * (r' : ℝ)) ^ 2 * (2 : ℝ) ^ (2 * T / (s : ℝ))
  have hB₀_pos : 0 < B₀ := by
    have hr'pos : (0 : ℝ) < r' := by exact_mod_cast hr'1
    positivity
  have h4r_le_B₀ : 4 * (r : ℝ) + 1 ≤ B₀ := by
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * T / (s : ℝ)) :=
      Real.one_le_rpow (by norm_num)
        (div_nonneg (mul_nonneg (by norm_num) hT_nn) (Nat.cast_nonneg s))
    have hr'r : (1 : ℝ) ≤ r' := by exact_mod_cast hr'1
    have h16 : (16 : ℝ) ≤ (4 * (r' : ℝ)) ^ 2 := by nlinarith
    have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr2
    have hstep : 4 * (r : ℝ) + 1 ≤ (2 * (r : ℝ) + 1) * (4 * (r' : ℝ)) ^ 2 := by nlinarith
    calc
      4 * (r : ℝ) + 1 ≤ (2 * (r : ℝ) + 1) * (4 * (r' : ℝ)) ^ 2 := hstep
      _ = (2 * (r : ℝ) + 1) * (4 * (r' : ℝ)) ^ 2 * 1 := (mul_one _).symm
      _ ≤ B₀ := mul_le_mul_of_nonneg_left h2ge1 (by linarith)
  let b₀ : ℕ := Nat.ceil B₀
  have hb₀_lt : (b₀ : ℝ) < B₀ + 1 := Nat.ceil_lt_add_one hB₀_pos.le
  obtain ⟨Cover, hCov_card, hCov, hMono⟩ :=
    exists_monoFinRect_cover_of_monoCoverNumber (composeGadget f g')
  have hCov_le_C : Cover.card ≤ C := by
    have hle := monoCoverNumber_composeGadget_dedupGadget_le f g
    rw [← ENat.natCast_toNat (monoCoverNumber_ne_top (composeGadget f (dedupGadget g))),
      ← ENat.natCast_toNat (monoCoverNumber_ne_top (composeGadget f g))] at hle
    exact hCov_card.trans (Nat.cast_le.mp hle)
  have hCov_le_T : (Cover.card : ℝ) ≤ (2 : ℝ) ^ T := by
    have h2T : (2 : ℝ) ^ T = (C : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hC_pos
    rw [h2T]
    exact_mod_cast hCov_le_C
  have ha₀_inv : (4 / 5 : ℝ) ^ a₀ * (subRank R g' Finset.univ Finset.univ : ℝ) < 5 := by
    have hsub_le : subRank R g' Finset.univ Finset.univ ≤ r :=
      (subRank_le_rank R g' _ _).trans hrk_dedup
    have h45_pow : (4 / 5 : ℝ) ^ a₀ ≤ (1 / 2 : ℝ) ^ kR := by
      dsimp [a₀]
      rw [pow_mul]
      refine pow_le_pow_left₀ (by norm_num) (by norm_num) kR
    have hsub_r : (subRank R g' Finset.univ Finset.univ : ℝ) ≤ (2 : ℝ) ^ kR :=
      (by exact_mod_cast hsub_le : (subRank R g' Finset.univ Finset.univ : ℝ) ≤ r).trans h2pow_kR
    calc
      (4 / 5 : ℝ) ^ a₀ * (subRank R g' Finset.univ Finset.univ : ℝ)
        ≤ (1 / 2 : ℝ) ^ kR * (2 : ℝ) ^ kR :=
          mul_le_mul h45_pow hsub_r (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
      _ = ((1 / 2 : ℝ) * 2) ^ kR := (mul_pow _ _ _).symm
      _ = 1 := by norm_num
      _ < 5 := by norm_num
  have hb₀_inv :
      (1 - (2 : ℝ) ^ (-(2 * T / (s : ℝ))) / (4 * (r' : ℝ)) ^ 2) ^ b₀ *
        (((Finset.univ : Finset (rowSigSet g)).card : ℝ) *
          ((Finset.univ : Finset (colSigSet g)).card : ℝ)) < 2 := by
    have hX : (Finset.univ : Finset (rowSigSet g)).card ≤ 2 ^ r := by
      rw [Finset.card_univ]
      exact (card_rowSigSet_le_two_pow_rank R g).trans (Nat.pow_le_pow_right (by omega) hrk_dedup)
    have hY : (Finset.univ : Finset (colSigSet g)).card ≤ 2 ^ r := by
      rw [Finset.card_univ]
      exact (card_colSigSet_le_two_pow_rank R g).trans (Nat.pow_le_pow_right (by omega) hrk_dedup)
    exact exp_shrink_card_lt_two hr'1 hT_nn hX hY
  have : Nonempty (rowSigSet g) := nonempty_rowSigSet g
  have : Nonempty (colSigSet g) := nonempty_colSigSet g
  obtain ⟨P, hP_leaves, hP_run⟩ :=
    build_submatrix_protocol R f hs_pos g' Cover hCov hMono T hT_nn hCov_le_T
      (a₀ + b₀) a₀ b₀ rfl Finset.univ Finset.univ Finset.univ_nonempty Finset.univ_nonempty
      ha₀_inv hb₀_inv
  have hPrun_all : P.run = g' := funext fun x ↦ funext fun y ↦
    hP_run x (Finset.mem_univ x) y (Finset.mem_univ y)
  have hab_le_2B : (a₀ + b₀ : ℝ) ≤ 2 * B₀ := by
    have ha_r : (a₀ : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast ha₀_le_4r
    linarith
  let kB : ℕ := Nat.ceil (Real.logb 2 (2 * B₀))
  have hkB_ge : 2 * B₀ ≤ (2 : ℝ) ^ kB := by
    have hceil : Real.logb 2 (2 * B₀) ≤ (kB : ℝ) := Nat.le_ceil _
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hceil
    rw [Real.rpow_logb (by norm_num) (by norm_num) (mul_pos (by norm_num) hB₀_pos),
      Real.rpow_natCast] at hpow
    exact hpow
  have hab_pow_2 : a₀ + b₀ ≤ 2 ^ kB := by
    have hle : ((a₀ + b₀ : ℕ) : ℝ) ≤ ((2 ^ kB : ℕ) : ℝ) := by
      push_cast; exact hab_le_2B.trans hkB_ge
    exact_mod_cast hle
  have hP_pow : P.leafCount ≤ 2 ^ (5 + a₀ * kB) := by
    calc
      P.leafCount ≤ 32 * Nat.choose (a₀ + b₀) a₀ := hP_leaves
      _ ≤ 32 * (a₀ + b₀) ^ a₀ := Nat.mul_le_mul_left 32 (nat_choose_le_pow _ _)
      _ ≤ 32 * (2 ^ kB) ^ a₀ := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hab_pow_2 a₀)
      _ = 2 ^ 5 * 2 ^ (kB * a₀) := by rw [← pow_mul]; norm_num
      _ = 2 ^ (5 + a₀ * kB) := by rw [← pow_add, mul_comm kB a₀]
  have hdet_g : (Protocol.ecomplexityFun g).toNat ≤ 4 * (5 + a₀ * kB) := by
    rw [← ecomplexityFun_dedupGadget_eq g]
    exact ecomplexityFun_le_four_mul_of_leafCount_le_pow P hPrun_all (5 + a₀ * kB) hP_pow
  have hkB_lt : (kB : ℝ) ≤ 11 * Real.logb 2 (r : ℝ) + 2 * T / (s : ℝ) :=
    ceil_logb_two_B_le hr2 hr'1 hr'le_r hT_nn
  have hdet_r : ((Protocol.ecomplexityFun g).toNat : ℝ) ≤ 4 * (5 + (a₀ : ℝ) * (kB : ℝ)) := by
    exact_mod_cast hdet_g
  have hprod_le : (a₀ : ℝ) * (kB : ℝ) ≤
      (8 * Real.logb 2 (r : ℝ)) * (11 * Real.logb 2 (r : ℝ) + 2 * T / (s : ℝ)) :=
    mul_le_mul ha₀_le_8L hkB_lt (Nat.cast_nonneg kB) (mul_nonneg (by norm_num) (by linarith))
  have hprod_exp : (a₀ : ℝ) * (kB : ℝ) ≤
      88 * (Real.logb 2 (r : ℝ)) ^ 2 + 16 * Real.logb 2 (r : ℝ) * (T / (s : ℝ)) := by
    have hring : (8 * Real.logb 2 (r : ℝ)) * (11 * Real.logb 2 (r : ℝ) + 2 * T / (s : ℝ)) =
        88 * (Real.logb 2 (r : ℝ)) ^ 2 + 16 * Real.logb 2 (r : ℝ) * (T / (s : ℝ)) := by ring
    linarith
  have hL_sq : (1 : ℝ) ≤ (Real.logb 2 (r : ℝ)) ^ 2 := by nlinarith
  have hfinal : ((Protocol.ecomplexityFun g).toNat : ℝ) ≤
      64 * Real.logb 2 (r : ℝ) * (T / (s : ℝ)) + 376 * (Real.logb 2 (r : ℝ)) ^ 2 := by
    linarith [hdet_r, hprod_exp, hL_sq]
  exact hfinal

/-- **Sensitivity lifting over an arbitrary field `R`** (two-stage form matching `thm:main`):
for every Boolean function `f : BooleanFunction n` and every finite gadget `g : X → Y → Bool` with
`2 ≤ rk_R(g)`,
`s(f) · ((1 / 376) · D(g) / log₂ rk_R(g) - log₂ rk_R(g)) ≤ log₂ C(f ∘ g) ≤ D(f ∘ g)`. -/
theorem sensitivity_lifting_field (R : Type*) [Field R] {n : ℕ} (f : BooleanFunction n)
    {X Y : Type*} [Finite X] [Fintype Y] (g : X → Y → Bool)
    (hr2 : 2 ≤ (communicationMatrix R g).rank) :
    (BitString.sensitivity f : ℝ) *
        ((1 / 376 : ℝ) * ((Protocol.ecomplexityFun g).toNat : ℝ) /
            Real.logb 2 ((communicationMatrix R g).rank : ℝ) -
          Real.logb 2 ((communicationMatrix R g).rank : ℝ)) ≤
      Real.logb 2 ((monoCoverNumber (composeGadget f g)).toNat : ℝ) ∧
      Real.logb 2 ((monoCoverNumber (composeGadget f g)).toNat : ℝ) ≤
        ((Protocol.ecomplexityFun (composeGadget f g)).toNat : ℝ) := by
  have ⟨hX, hY⟩ := nonempty_of_rank_pos (by omega : 1 ≤ (communicationMatrix R g).rank)
  have : Nonempty X := hX
  have : Nonempty Y := hY
  refine ⟨?_, logb_monoCoverNumber_le_ecomplexityFun (composeGadget f g)⟩
  set C := (monoCoverNumber (composeGadget f g)).toNat
  have hC_ge1 : 1 ≤ C := by
    have h1 : (1 : ℕ∞) ≤ monoCoverNumber (composeGadget f g) :=
      one_le_monoCoverNumber (composeGadget f g)
    rw [← ENat.natCast_toNat (monoCoverNumber_ne_top _)] at h1
    exact Nat.cast_le.mp h1
  have hlogC_nn : 0 ≤ Real.logb 2 (C : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hC_ge1)
  by_cases hs0 : BitString.sensitivity f = 0
  · simp [hs0, hlogC_nn]
  · have hs_pos : 1 ≤ BitString.sensitivity f := Nat.pos_of_ne_zero hs0
    have hupper := sensitivity_lifting_upper_field R f hs_pos g
    dsimp only at hupper
    have hmax : max 2 (communicationMatrix R g).rank = (communicationMatrix R g).rank :=
      max_eq_right hr2
    rw [hmax] at hupper
    set L := Real.logb 2 ((communicationMatrix R g).rank : ℝ)
    have hL_ge1 : (1 : ℝ) ≤ L := by
      have h1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
      rw [← h1]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hr2)
    have hL_pos : 0 < L := by linarith
    have hs_r : (0 : ℝ) < (BitString.sensitivity f : ℝ) := by exact_mod_cast hs_pos
    have hcoeff : 64 * L * (Real.logb 2 (C : ℝ) / (BitString.sensitivity f : ℝ)) ≤
        376 * L * (Real.logb 2 (C : ℝ) / (BitString.sensitivity f : ℝ)) := by
      have hq_nn : 0 ≤ Real.logb 2 (C : ℝ) / (BitString.sensitivity f : ℝ) :=
        div_nonneg hlogC_nn hs_r.le
      nlinarith
    have h376 : ((Protocol.ecomplexityFun g).toNat : ℝ) ≤
        376 * L * (Real.logb 2 (C : ℝ) / (BitString.sensitivity f : ℝ) + L) := by
      linarith
    have hdiv_L : ((Protocol.ecomplexityFun g).toNat : ℝ) / (376 * L) ≤
        Real.logb 2 (C : ℝ) / (BitString.sensitivity f : ℝ) + L := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hsub : (1 / 376 : ℝ) * ((Protocol.ecomplexityFun g).toNat : ℝ) / L - L ≤
        Real.logb 2 (C : ℝ) / (BitString.sensitivity f : ℝ) := by
      have hrew : (1 / 376 : ℝ) * ((Protocol.ecomplexityFun g).toNat : ℝ) / L =
          ((Protocol.ecomplexityFun g).toNat : ℝ) / (376 * L) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsub hs_r.le
    have hrhs : (BitString.sensitivity f : ℝ) *
        (Real.logb 2 (C : ℝ) / (BitString.sensitivity f : ℝ)) = Real.logb 2 (C : ℝ) :=
      mul_div_cancel₀ _ hs_r.ne'
    linarith

/-- **Theorem 1 (`thm:main`)** (`arXiv:2503.24351`, Section 1): there exist universal constants
`c₀ ≥ 1` and `c > 0` (explicitly `c₀ = 5` and `c = 1 / 376`) such that for every `f : {0,1}ⁿ →
{0,1}` and every finite gadget `g : X × Y → {0,1}` with `D(g) ≥ c₀`,
`D(f ∘ g) ≥ log₂ C(f ∘ g) ≥ s(f) · (c · D(g) / log₂ rk_ℝ(g) - log₂ rk_ℝ(g))`. -/
theorem main_theorem.{u, v} :
    ∃ c₀ : ℕ, 1 ≤ c₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} (f : BooleanFunction n) {X : Type u} {Y : Type v} [Finite X] [Fintype Y]
        (g : X → Y → Bool),
        (c₀ : ℕ∞) ≤ Protocol.ecomplexityFun g →
        (BitString.sensitivity f : ℝ) *
            (c * ((Protocol.ecomplexityFun g).toNat : ℝ) /
                Real.logb 2 ((communicationMatrix ℝ g).rank : ℝ) -
              Real.logb 2 ((communicationMatrix ℝ g).rank : ℝ)) ≤
          Real.logb 2 ((monoCoverNumber (composeGadget f g)).toNat : ℝ) ∧
          Real.logb 2 ((monoCoverNumber (composeGadget f g)).toNat : ℝ) ≤
            ((Protocol.ecomplexityFun (composeGadget f g)).toNat : ℝ) := by
  refine ⟨5, by omega, 1 / 376, by norm_num, ?_⟩
  intro n f X Y _ _ g hD
  have hrk : 4 ≤ (communicationMatrix ℝ g).rank := by
    have h := hD.trans (ecomplexityFun_le_rank_add_one ℝ g)
    have hnat : 5 ≤ (communicationMatrix ℝ g).rank + 1 := by exact_mod_cast h
    omega
  exact sensitivity_lifting_field ℝ f g (by omega)

/-- **Theorem 2 (`thm:xor-lemma`)** (`arXiv:2503.24351`, Section 1): applying Theorem 1 to
`f = parity n` (`s(⊕_n) = n`) gives the deterministic XOR lemma
`D(⊕_n ∘ g) ≥ log₂ C(⊕_n ∘ g) ≥ n · (c · D(g) / log₂ rk_ℝ(g) - log₂ rk_ℝ(g))`. -/
theorem xor_lemma.{u, v} :
    ∃ c₀ : ℕ, 1 ≤ c₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) {X : Type u} {Y : Type v} [Finite X] [Fintype Y] (g : X → Y → Bool),
        (c₀ : ℕ∞) ≤ Protocol.ecomplexityFun g →
        (n : ℝ) *
            (c * ((Protocol.ecomplexityFun g).toNat : ℝ) /
                Real.logb 2 ((communicationMatrix ℝ g).rank : ℝ) -
              Real.logb 2 ((communicationMatrix ℝ g).rank : ℝ)) ≤
          Real.logb 2 ((monoCoverNumber (composeGadget (parity n) g)).toNat : ℝ) ∧
          Real.logb 2 ((monoCoverNumber (composeGadget (parity n) g)).toNat : ℝ) ≤
            ((Protocol.ecomplexityFun (composeGadget (parity n) g)).toNat : ℝ) := by
  obtain ⟨c₀, hc₀, c, hc, hmain⟩ := main_theorem.{u, v}
  refine ⟨c₀, hc₀, c, hc, fun n X Y _ _ g hD ↦ ?_⟩
  simpa [BitString.sensitivity_parity] using hmain (parity n) g hD

end Papers.arxiv_2503_24351
