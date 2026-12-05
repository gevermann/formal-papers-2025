module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Dupre la Tour, Kaito Fujii,
   "Discrepancy And Fair Division For Non-Additive Valuations", arXiv:2509.16802,
   https://arxiv.org/abs/2509.16802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16802.SemiSimplicial
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bar Complex `EG`, Cone Contraction, and Elementary Cocycles

Defines the standard bar semi-simplicial set `barSimplicialSet G` with its free translation action
`barFreeGAction G`, base vertex `barZeroVertex G`, and explicit cone contraction `barContract`,
together with the `G`-invariant `ZMod p`-cocycles on `G = Fin ν → ZMod p`:

- `barCocycleOne`: the degree-1 cocycle `x_α(g₀, g₁) = ⟨α, g₁ - g₀⟩`
- `barBocksteinTwo`: the degree-2 Bockstein cocycle
  `y_α(g₀, g₁, g₂) = ⌊(val ⟨α, g₁ - g₀⟩ + val ⟨α, g₂ - g₁⟩) / p⌋ mod p`.
-/

public section

namespace Papers.arxiv_2509_16802

open scoped BigOperators

/-- The standard bar semi-simplicial set `EG`, whose `q`-simplices are `(q + 1)`-tuples in `G`. -/
@[expose]
def barSimplicialSet (G : Type) : SemiSimplicialSet where
  Simplex q := Fin (q + 1) → G
  map α σ := σ ∘ α
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- Free translation action of `G` on `barSimplicialSet G`. -/
@[expose]
def barFreeGAction (G : Type) [AddCommGroup G] : FreeGAction G (barSimplicialSet G) where
  act g σ i := g + σ i
  act_zero _ := funext fun _ ↦ zero_add _
  act_add g h _ := funext fun _ ↦ add_assoc g h _
  act_map _ _ _ := rfl
  act_free {q g σ} heq := by
    have h0 : g + σ 0 = σ 0 := congrFun heq 0
    have h1 := congrArg (· - σ 0) h0
    simpa using h1

/-- Base `0`-simplex `(0)` in `barSimplicialSet G`. -/
@[expose]
def barZeroVertex (G : Type) [Zero G] : (barSimplicialSet G).Simplex 0 :=
  fun _ ↦ 0

/-- Cone simplex `(0, g₀, …, g_q)` in `barSimplicialSet G`. -/
@[expose]
def barCone (G : Type) [Zero G] {q : ℕ} (σ : (barSimplicialSet G).Simplex q) :
    (barSimplicialSet G).Simplex (q + 1) :=
  Fin.cons 0 σ

/-- Explicit cone contraction `s : C_q(EG; R) → C_{q+1}(EG; R)` sending `σ ↦ (0, σ)`. -/
noncomputable def barContract (G : Type) [Zero G] (R : Type*) [CommRing R] {q : ℕ}
    (c : SChain (barSimplicialSet G) R q) : SChain (barSimplicialSet G) R (q + 1) :=
  c.sum fun σ r ↦ Finsupp.single (barCone G σ) r

/-- Zero preservation of `barContract`. -/
@[simp]
theorem barContract_zero (G : Type) [Zero G] (R : Type*) [CommRing R] {q : ℕ} :
    barContract G R (0 : SChain (barSimplicialSet G) R q) = 0 :=
  Finsupp.sum_zero_index

/-- Additivity of `barContract`. -/
theorem barContract_add (G : Type) [Zero G] (R : Type*) [CommRing R] {q : ℕ}
    (c₁ c₂ : SChain (barSimplicialSet G) R q) :
    barContract G R (c₁ + c₂) = barContract G R c₁ + barContract G R c₂ :=
  Finsupp.sum_add_index' (fun _ ↦ Finsupp.single_zero _) (fun _ _ _ ↦ Finsupp.single_add _ _ _)

/-- Action of `barContract` on a single basis chain. -/
theorem barContract_single (G : Type) [Zero G] (R : Type*) [CommRing R] {q : ℕ}
    (σ : (barSimplicialSet G).Simplex q) (r : R) :
    barContract G R (Finsupp.single σ r) = Finsupp.single (barCone G σ) r :=
  Finsupp.sum_single_index (Finsupp.single_zero _)

/-- Scalar linearity of `barContract`. -/
theorem barContract_smul (G : Type) [Zero G] (R : Type*) [CommRing R] {q : ℕ}
    (a : R) (c : SChain (barSimplicialSet G) R q) :
    barContract G R (a • c) = a • barContract G R c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [smul_add, barContract_add, barContract_add, smul_add, h₁, h₂]
  · intro σ r
    rw [Finsupp.smul_single, smul_eq_mul, barContract_single, barContract_single,
      Finsupp.smul_single, smul_eq_mul]

/-- Contracting homotopy identity at degree `0` on `barSimplicialSet G`. -/
theorem sBdry_barContract_zero (G : Type) [Zero G] (R : Type*) [CommRing R]
    (c : SChain (barSimplicialSet G) R 0) :
    sBdry (barSimplicialSet G) R (barContract G R c) =
      c - sAug (barSimplicialSet G) R c • Finsupp.single (barZeroVertex G) 1 := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [barContract_add, sBdry_add, sAug_add, add_smul, h₁, h₂]
    abel
  · intro σ r
    rw [barContract_single, sBdry_single, sAug_single, sBdryCell_eq, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, smul_add, Finsupp.smul_single,
      smul_eq_mul, mul_one, mul_neg]
    have h0 : (barSimplicialSet G).face 0 (barCone G σ) = σ := by
      funext k
      rw [SemiSimplicialSet.face_eq_map]
      simp only [barSimplicialSet, barCone, Function.comp_apply,
        Fin.coe_succAboveOrderEmb, Fin.succAbove_zero]
      rfl
    have h1 : (barSimplicialSet G).face 1 (barCone G σ) = barZeroVertex G := by
      funext k
      fin_cases k
      rfl
    rw [h0, h1, Finsupp.single_neg, sub_eq_add_neg]

/-- Contracting homotopy identity at degree `q + 1` on `barSimplicialSet G`. -/
theorem sBdry_barContract_succ (G : Type) [Zero G] (R : Type*) [CommRing R] {q : ℕ}
    (c : SChain (barSimplicialSet G) R (q + 1)) :
    sBdry (barSimplicialSet G) R (barContract G R c) +
      barContract G R (sBdry (barSimplicialSet G) R c) = c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [barContract_add, sBdry_add, sBdry_add, barContract_add]
    calc (sBdry _ R (barContract G R c₁) + sBdry _ R (barContract G R c₂)) +
          (barContract G R (sBdry _ R c₁) + barContract G R (sBdry _ R c₂))
        = (sBdry _ R (barContract G R c₁) + barContract G R (sBdry _ R c₁)) +
          (sBdry _ R (barContract G R c₂) + barContract G R (sBdry _ R c₂)) := by abel
      _ = c₁ + c₂ := by rw [h₁, h₂]
  · intro σ r
    rw [barContract_single, sBdry_single, sBdry_single, barContract_smul, ← smul_add]
    suffices h : sBdryCell (barSimplicialSet G) R (barCone G σ) +
        barContract G R (sBdryCell (barSimplicialSet G) R σ) = Finsupp.single σ 1 by
      rw [h, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [sBdryCell_eq, sBdryCell_eq, Fin.sum_univ_succ]
    have h0 : (barSimplicialSet G).face 0 (barCone G σ) = σ := by
      funext k
      rw [SemiSimplicialSet.face_eq_map]
      simp only [barSimplicialSet, barCone, Function.comp_apply,
        Fin.coe_succAboveOrderEmb, Fin.succAbove_zero]
      rfl
    rw [h0, Fin.val_zero, pow_zero]
    have hsum : ∀ (s : Finset (Fin (q + 2)))
        (f : Fin (q + 2) → SChain (barSimplicialSet G) R q),
        barContract G R (∑ i ∈ s, f i) = ∑ i ∈ s, barContract G R (f i) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, barContract_add, ih, Finset.sum_insert ha]
    rw [hsum, add_assoc]
    suffices hcancel :
        (∑ i : Fin (q + 2),
          Finsupp.single ((barSimplicialSet G).face i.succ (barCone G σ)) ((-1 : R) ^ i.succ.val)) +
        (∑ i : Fin (q + 2),
          barContract G R (Finsupp.single ((barSimplicialSet G).face i σ) ((-1 : R) ^ i.val))) =
        0 by
      rw [hcancel, add_zero]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [barContract_single]
    have hface : (barSimplicialSet G).face i.succ (barCone G σ) =
        barCone G ((barSimplicialSet G).face i σ) := by
      funext k
      refine Fin.cases ?_ ?_ k
      · rfl
      · intro k'
        have hidx : i.succ.succAbove k'.succ = (i.succAbove k').succ := by
          apply Fin.ext
          simp only [Fin.succAbove]
          split_ifs <;>
            simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
        change (Fin.cons 0 σ : Fin (q + 3) → G) (i.succ.succAbove k'.succ) =
          (Fin.cons 0 (σ ∘ i.succAbove) : Fin (q + 2) → G) k'.succ
        rw [hidx]
        rfl
    rw [hface, ← Finsupp.single_add, Fin.val_succ, pow_succ]
    have hneg : (-1 : R) ^ i.val * (-1 : R) + (-1 : R) ^ i.val = 0 := by ring
    rw [hneg, Finsupp.single_zero]

/-- Linear pairing `⟨α, v⟩ = ∑ r, α r * v r` on `Fin ν → ZMod p`. -/
@[expose]
def zmodDot {p ν : ℕ} (α v : Fin ν → ZMod p) : ZMod p :=
  ∑ r : Fin ν, α r * v r

/-- Right additivity of `zmodDot`. -/
theorem zmodDot_add {p ν : ℕ} (α v w : Fin ν → ZMod p) :
    zmodDot α (v + w) = zmodDot α v + zmodDot α w := by
  simp only [zmodDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left additivity of `zmodDot`. -/
theorem zmodDot_add_left {p ν : ℕ} (α β v : Fin ν → ZMod p) :
    zmodDot (α + β) v = zmodDot α v + zmodDot β v := by
  simp only [zmodDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right subtractivity of `zmodDot`. -/
theorem zmodDot_sub {p ν : ℕ} (α v w : Fin ν → ZMod p) :
    zmodDot α (v - w) = zmodDot α v - zmodDot α w := by
  simp only [zmodDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Left negation of `zmodDot`. -/
theorem zmodDot_neg_left {p ν : ℕ} (α v : Fin ν → ZMod p) :
    zmodDot (-α) v = -zmodDot α v := by
  simp only [zmodDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Right negation of `zmodDot`. -/
theorem zmodDot_neg_right {p ν : ℕ} (α v : Fin ν → ZMod p) :
    zmodDot α (-v) = -zmodDot α v := by
  simp only [zmodDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Right zero annihilation of `zmodDot`. -/
@[simp]
theorem zmodDot_zero_right {p ν : ℕ} (α : Fin ν → ZMod p) :
    zmodDot α 0 = 0 := by
  simp [zmodDot]

/-- Left zero annihilation of `zmodDot`. -/
@[simp]
theorem zmodDot_zero_left {p ν : ℕ} (v : Fin ν → ZMod p) :
    zmodDot 0 v = 0 := by
  simp [zmodDot]

/-- Pairing with a standard basis vector on the right. -/
theorem zmodDot_single_right {p ν : ℕ} (α : Fin ν → ZMod p) (r : Fin ν) (a : ZMod p) :
    zmodDot α (Pi.single r a) = α r * a := by
  classical
  unfold zmodDot
  rw [Finset.sum_eq_single r]
  · simp
  · intro i _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ r) h

/-- Pairing with a standard basis vector on the left. -/
theorem zmodDot_single_left {p ν : ℕ} (r : Fin ν) (a : ZMod p) (v : Fin ν → ZMod p) :
    zmodDot (Pi.single r a) v = a * v r := by
  classical
  unfold zmodDot
  rw [Finset.sum_eq_single r]
  · simp
  · intro i _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ r) h

/-- Standard `G`-invariant degree-1 cocycle `x_α(g₀, g₁) = ⟨α, g₁ - g₀⟩` on `EG`. -/
@[expose]
def barCocycleOne (p ν : ℕ) (α : Fin ν → ZMod p) :
    SCochain (barSimplicialSet (Fin ν → ZMod p)) (ZMod p) 1 :=
  fun σ ↦ zmodDot α (σ 1 - σ 0)

/-- `barCocycleOne` is `G`-invariant. -/
theorem isGInvariant_barCocycleOne (p ν : ℕ) (α : Fin ν → ZMod p) :
    IsGInvariantSCochain (barFreeGAction (Fin ν → ZMod p)) (barCocycleOne p ν α) := by
  intro g σ
  simp only [barCocycleOne, barFreeGAction]
  congr 1
  funext r
  simp [Pi.sub_apply]

/-- `barCocycleOne` is a 1-cocycle. -/
theorem sCobdry_barCocycleOne (p ν : ℕ) (α : Fin ν → ZMod p) :
    sCobdry (barCocycleOne p ν α) = 0 := by
  funext σ
  rw [sCobdry_one_apply]
  have hf0 : (barSimplicialSet (Fin ν → ZMod p)).face 0 σ = ![σ 1, σ 2] := by
    funext i; fin_cases i <;> rfl
  have hf1 : (barSimplicialSet (Fin ν → ZMod p)).face 1 σ = ![σ 0, σ 2] := by
    funext i; fin_cases i <;> rfl
  have hf2 : (barSimplicialSet (Fin ν → ZMod p)).face 2 σ = ![σ 0, σ 1] := by
    funext i; fin_cases i <;> rfl
  rw [hf0, hf1, hf2]
  simp only [barCocycleOne, Matrix.cons_val_zero, Matrix.cons_val_one, zmodDot_sub, Pi.zero_apply]
  ring

/-- Standard `G`-invariant degree-2 Bockstein cocycle on `EG`:
`y_α(g₀, g₁, g₂) = ⌊(val ⟨α, g₁ - g₀⟩ + val ⟨α, g₂ - g₁⟩) / p⌋ mod p`. -/
@[expose]
def barBocksteinTwo (p ν : ℕ) (α : Fin ν → ZMod p) :
    SCochain (barSimplicialSet (Fin ν → ZMod p)) (ZMod p) 2 :=
  fun σ ↦ ((((zmodDot α (σ 1 - σ 0)).val + (zmodDot α (σ 2 - σ 1)).val) / p : ℕ) : ZMod p)

/-- Evaluation of `barBocksteinTwo` on an iterated cone simplex `(0, g₁, g₁ + g₂)`. -/
theorem barBocksteinTwo_barCone_act (p ν : ℕ) (α : Fin ν → ZMod p) (g₁ g₂ : Fin ν → ZMod p) :
    barBocksteinTwo p ν α
      (barCone (Fin ν → ZMod p)
        ((barFreeGAction (Fin ν → ZMod p)).act g₁
          (barCone (Fin ν → ZMod p)
            ((barFreeGAction (Fin ν → ZMod p)).act g₂
              (barZeroVertex (Fin ν → ZMod p)))))) =
      ((((zmodDot α g₁).val + (zmodDot α g₂).val) / p : ℕ) : ZMod p) := by
  unfold barBocksteinTwo
  have h0 : (barCone (Fin ν → ZMod p)
      ((barFreeGAction (Fin ν → ZMod p)).act g₁
        (barCone (Fin ν → ZMod p)
          ((barFreeGAction (Fin ν → ZMod p)).act g₂
            (barZeroVertex (Fin ν → ZMod p)))))) 0 = 0 := rfl
  have h1 : (barCone (Fin ν → ZMod p)
      ((barFreeGAction (Fin ν → ZMod p)).act g₁
        (barCone (Fin ν → ZMod p)
          ((barFreeGAction (Fin ν → ZMod p)).act g₂
            (barZeroVertex (Fin ν → ZMod p)))))) 1 = g₁ + 0 := rfl
  have h2 : (barCone (Fin ν → ZMod p)
      ((barFreeGAction (Fin ν → ZMod p)).act g₁
        (barCone (Fin ν → ZMod p)
          ((barFreeGAction (Fin ν → ZMod p)).act g₂
            (barZeroVertex (Fin ν → ZMod p)))))) 2 = g₁ + (g₂ + 0) := rfl
  rw [h0, h1, h2]
  have hs01 : g₁ + (0 : Fin ν → ZMod p) - 0 = g₁ := by abel
  have hs12 : g₁ + (g₂ + (0 : Fin ν → ZMod p)) - (g₁ + 0) = g₂ := by abel
  rw [hs01, hs12]

/-- `barBocksteinTwo` is `G`-invariant. -/
theorem isGInvariant_barBocksteinTwo (p ν : ℕ) (α : Fin ν → ZMod p) :
    IsGInvariantSCochain (barFreeGAction (Fin ν → ZMod p)) (barBocksteinTwo p ν α) := by
  intro g σ
  simp only [barBocksteinTwo]
  have h1 : ((barFreeGAction (Fin ν → ZMod p)).act g σ 1) -
      ((barFreeGAction (Fin ν → ZMod p)).act g σ 0) = σ 1 - σ 0 := by
    funext r; simp [barFreeGAction, Pi.sub_apply]
  have h2 : ((barFreeGAction (Fin ν → ZMod p)).act g σ 2) -
      ((barFreeGAction (Fin ν → ZMod p)).act g σ 1) = σ 2 - σ 1 := by
    funext r; simp [barFreeGAction, Pi.sub_apply]
  rw [h1, h2]

/-- Carry identity in `ℤ` for `ZMod p` addition when `0 < p`. -/
theorem int_mul_zmod_carry {p : ℕ} [NeZero p] (a b : ZMod p) :
    (p : ℤ) * ((((a.val + b.val) / p : ℕ) : ℤ)) =
      (a.val : ℤ) + (b.val : ℤ) - ((a + b).val : ℤ) := by
  have hdiv : (a.val + b.val) % p + p * ((a.val + b.val) / p) = a.val + b.val :=
    Nat.mod_add_div (a.val + b.val) p
  have hval : (a + b).val = (a.val + b.val) % p := ZMod.val_add a b
  rw [← hval] at hdiv
  have hz : (((a + b).val + p * ((a.val + b.val) / p) : ℕ) : ℤ) = ((a.val + b.val : ℕ) : ℤ) := by
    exact_mod_cast hdiv
  have hcast1 : (((a + b).val + p * ((a.val + b.val) / p) : ℕ) : ℤ) =
      ((a + b).val : ℤ) + (p : ℤ) * (((a.val + b.val) / p : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul]
  have hcast2 : ((a.val + b.val : ℕ) : ℤ) = (a.val : ℤ) + (b.val : ℤ) := Nat.cast_add _ _
  linarith

/-- `barBocksteinTwo` is a 2-cocycle for every prime `p`. -/
theorem sCobdry_barBocksteinTwo (p ν : ℕ) [Fact p.Prime] (α : Fin ν → ZMod p) :
    sCobdry (barBocksteinTwo p ν α) = 0 := by
  funext σ
  rw [sCobdry_two_apply]
  have hf0 : (barSimplicialSet (Fin ν → ZMod p)).face 0 σ = ![σ 1, σ 2, σ 3] := by
    funext i; fin_cases i <;> rfl
  have hf1 : (barSimplicialSet (Fin ν → ZMod p)).face 1 σ = ![σ 0, σ 2, σ 3] := by
    funext i; fin_cases i <;> rfl
  have hf2 : (barSimplicialSet (Fin ν → ZMod p)).face 2 σ = ![σ 0, σ 1, σ 3] := by
    funext i; fin_cases i <;> rfl
  have hf3 : (barSimplicialSet (Fin ν → ZMod p)).face 3 σ = ![σ 0, σ 1, σ 2] := by
    funext i; fin_cases i <;> rfl
  rw [hf0, hf1, hf2, hf3]
  set x01 := zmodDot α (σ 1 - σ 0)
  set x12 := zmodDot α (σ 2 - σ 1)
  set x23 := zmodDot α (σ 3 - σ 2)
  set x02 := zmodDot α (σ 2 - σ 0)
  set x13 := zmodDot α (σ 3 - σ 1)
  set x03 := zmodDot α (σ 3 - σ 0)
  have h02 : x01 + x12 = x02 := by
    simp only [x01, x12, x02, ← zmodDot_add]
    congr 1; funext r; simp [Pi.add_apply, Pi.sub_apply]
  have h13 : x12 + x23 = x13 := by
    simp only [x12, x23, x13, ← zmodDot_add]
    congr 1; funext r; simp [Pi.add_apply, Pi.sub_apply]
  have h03a : x02 + x23 = x03 := by
    simp only [x02, x23, x03, ← zmodDot_add]
    congr 1; funext r; simp [Pi.add_apply, Pi.sub_apply]
  have h03b : x01 + x13 = x03 := by
    simp only [x01, x13, x03, ← zmodDot_add]
    congr 1; funext r; simp [Pi.add_apply, Pi.sub_apply]
  have c0 := int_mul_zmod_carry x12 x23
  have c1 := int_mul_zmod_carry x02 x23
  have c2 := int_mul_zmod_carry x01 x13
  have c3 := int_mul_zmod_carry x01 x12
  rw [h13] at c0
  rw [h03a] at c1
  rw [h03b] at c2
  rw [h02] at c3
  have hp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hint :
      ((((x12.val + x23.val) / p : ℕ) : ℤ) - (((x02.val + x23.val) / p : ℕ) : ℤ) +
        (((x01.val + x13.val) / p : ℕ) : ℤ) - (((x01.val + x12.val) / p : ℕ) : ℤ)) = 0 := by
    apply mul_left_cancel₀ hp
    linarith
  have hcast := congrArg (Int.cast (R := ZMod p)) hint
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_zero] at hcast
  have hb0 : barBocksteinTwo p ν α ![σ 1, σ 2, σ 3] = (((x12.val + x23.val) / p : ℕ) : ZMod p) :=
    rfl
  have hb1 : barBocksteinTwo p ν α ![σ 0, σ 2, σ 3] = (((x02.val + x23.val) / p : ℕ) : ZMod p) :=
    rfl
  have hb2 : barBocksteinTwo p ν α ![σ 0, σ 1, σ 3] = (((x01.val + x13.val) / p : ℕ) : ZMod p) :=
    rfl
  have hb3 : barBocksteinTwo p ν α ![σ 0, σ 1, σ 2] = (((x01.val + x12.val) / p : ℕ) : ZMod p) :=
    rfl
  rw [hb0, hb1, hb2, hb3, hcast]
  rfl

end Papers.arxiv_2509_16802
