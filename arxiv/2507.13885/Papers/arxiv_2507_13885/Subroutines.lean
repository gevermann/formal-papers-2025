module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Seddighin, Saeed Seddighin, "Quantum
   Pattern Matching with Wildcards", arXiv:2507.13885, https://arxiv.org/abs/2507.13885.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13885.Combinatorics
public import Papers.arxiv_2507_13885.ElementListing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Quantum Subroutines for Pattern Matching with Wildcards

This module constructs all Section 3 subroutines of *Quantum Pattern Matching with Wildcards*
(Masoud Seddighin, Saeed Seddighin, `arXiv:2507.13885`) directly in `ValueAlg`
(`Cslib.Quantum.runValue`):

- **Canonical oracle encoding** (`alphBits`, `alphEnc`, `inputTable`, `ValueAlg.reindexOracle`):
  packs `(A, B)` as `Sum.elim A B : Fin n ⊕ Fin m → Option Alph` with an explicit self-inverse
  XOR oracle encoding `alphEnc Alph : Option Alph ↪ BitString (alphBits Alph)`.
- **Position verification & direct search** (`verifyMatchAtAlg`, `directSearchAlg`): verifies a
  single candidate match position in `O(√m · log(1 / δ))` queries and handles small/large-`k`
  boundary regimes (`k < 2 ∨ m ≤ k`) in `O(√(n - m + 1) · √m · log²(n / δ))` queries.
- **Step 1 — Case 1 vs Case 2 detection** (`detectCaseAlg`, `main.tex:218`): finds either a shift
  `1 ≤ d < k` with `shiftSum B d ≤ 6 * k` or certifies Case 1 (`∀ 1 ≤ d < k, 3 * k ≤ shiftSum B d`)
  in `O(√m · (log(m / δ) + 2)²)` queries.
- **Step 2a — Case 1 algorithm** (`caseOneIntervalAlg`, `caseOneAlg`, `main.tex:222-241`):
  partitions `[0, n - m]` into `⌈(n - m + 1) / k⌉` intervals of length `≤ k`, using Lemma 1 and
  nested `searchSubroutine` + `verifyMatchAtAlg` to decide `HasWildcardMatch A B` in
  `O((m / √k + √m) · (log(m / δ) + 2)³)` queries.
-/

public section

namespace Papers.arxiv_2507_13885

open Finset Real Cslib.Quantum Cslib Cslib.BitString

/-! ### Canonical Alphabet Encoding & Oracle Reindexing -/

section OracleEncoding

/-- Pointwise predicate congruence for `ValueAlg.prob`, avoiding `DecidablePred` motive issues. -/
theorem ValueAlg.prob_congr {ι D : Type} [Fintype ι] [DecidableEq ι]
    {b : ℕ} {enc : D ↪ BitString b} {α : Type} (A : ValueAlg ι D b enc α) (H : ι → D)
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a ↔ Q a) :
    A.prob H P = A.prob H Q := by
  rw [ValueAlg.prob_eq_measureProb, ValueAlg.prob_eq_measureProb]
  congr 1; ext p; simp [h]

/-- Bit width `b = ⌈log₂ (|Alph| + 1)⌉` for encoding `Option Alph` into `BitString b`. -/
@[expose] def alphBits (Alph : Type) [Fintype Alph] : ℕ :=
  Nat.clog 2 (Fintype.card (Option Alph))

/-- Binary bit-string embedding `Fin (2^b) ↪ BitString b`. -/
def finPowTwoToBitString (b : ℕ) : Fin (2 ^ b) ↪ BitString b where
  toFun k j := k.1.testBit j.1
  inj' a b' h := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < b
    · exact congrFun h ⟨i, hi⟩
    · have ha : a.1 < 2 ^ i := lt_of_lt_of_le a.2 (Nat.pow_le_pow_right (by decide) (by omega))
      have hb' : b'.1 < 2 ^ i := lt_of_lt_of_le b'.2 (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb']

/-- Canonical injection `Option Alph ↪ BitString (alphBits Alph)` for any finite alphabet `Alph`. -/
noncomputable def alphEnc (Alph : Type) [Fintype Alph] : Option Alph ↪ BitString (alphBits Alph) :=
  let e := Fintype.equivFin (Option Alph)
  let hle : Fintype.card (Option Alph) ≤ 2 ^ alphBits Alph :=
    Nat.le_pow_clog (show 1 < 2 by decide) _
  (e.toEmbedding.trans (Fin.castLEOrderEmb hle).toEmbedding).trans
    (finPowTwoToBitString (alphBits Alph))

/-- Combined oracle table `Fin n ⊕ Fin m → Option Alph` for text `A` and pattern `B`. -/
@[expose] def inputTable {Alph : Type*} {n m : ℕ}
    (A : Fin n → Option Alph) (B : Fin m → Option Alph) : Fin n ⊕ Fin m → Option Alph :=
  Sum.elim A B

@[simp] theorem inputTable_inl {Alph : Type*} {n m : ℕ}
    (A : Fin n → Option Alph) (B : Fin m → Option Alph) (i : Fin n) :
    inputTable A B (Sum.inl i) = A i := rfl

@[simp] theorem inputTable_inr {Alph : Type*} {n m : ℕ}
    (A : Fin n → Option Alph) (B : Fin m → Option Alph) (j : Fin m) :
    inputTable A B (Sum.inr j) = B j := rfl

/-- Boolean mismatch predicate on two `Option Alph` symbols (`true` iff they do NOT match). -/
@[expose] def mismatchBool {Alph : Type*} [DecidableEq Alph] (x y : Option Alph) : Bool :=
  !decide (charMatch x y)

theorem mismatchBool_eq_true_iff {Alph : Type*} [DecidableEq Alph] (x y : Option Alph) :
    mismatchBool x y = true ↔ ¬ charMatch x y := by
  simp [mismatchBool]

/-- Boolean shifted-matching predicate on two `Option Alph` symbols (`true` iff `S = 1`). -/
@[expose] def shiftPairBool {Alph : Type*} [DecidableEq Alph] (x y : Option Alph) : Bool :=
  decide (x = none ∨ y = none ∨ x ≠ y)

theorem shiftPairBool_eq_true_iff {Alph : Type*} [DecidableEq Alph] (x y : Option Alph) :
    shiftPairBool x y = true ↔ x = none ∨ y = none ∨ x ≠ y := by
  simp [shiftPairBool]

/-- Lift a `ValueAlg` over `ι₁` to `ι₂` along an injective oracle map `f : ι₁ → ι₂` at zero extra
query cost (used to embed each length-`(2m - 1)` block sub-instance into the full text `A`). -/
noncomputable def ValueAlg.reindexOracle {ι₁ ι₂ D α : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {b : ℕ} {enc : D ↪ BitString b} (f : ι₁ → ι₂) (hf : Function.Injective f)
    (A : ValueAlg ι₁ D b enc α) (defaultOut : α) : ValueAlg ι₂ D b enc α := by
  classical
  let embed : ValueState ι₁ (BitString b) A.Work → ValueState ι₂ (BitString b) A.Work := fun ψ =>
    WithLp.toLp 2 fun (i₂, v, w) =>
      if h : ∃ i₁ : ι₁, f i₁ = i₂ then ψ.ofLp (Classical.choose h, v, w) else 0
  let liftIso (U : ValueState ι₁ (BitString b) A.Work →ₗᵢ[ℂ]
      ValueState ι₁ (BitString b) A.Work) :
      ValueState ι₂ (BitString b) A.Work →ₗᵢ[ℂ] ValueState ι₂ (BitString b) A.Work :=
    { toFun := fun ψ => WithLp.toLp 2 fun (i₂, v, w) =>
        if h : ∃ i₁ : ι₁, f i₁ = i₂ then
          (U (WithLp.toLp 2 fun (i₁', v', w') => ψ.ofLp (f i₁', v', w'))).ofLp
            (Classical.choose h, v, w)
        else ψ.ofLp (i₂, v, w)
      map_add' := fun ψ φ => by
        ext ⟨i₂, v, w⟩
        dsimp only [PiLp.add_apply]
        split_ifs with h
        · have hadd : (WithLp.toLp 2 fun (i₁', v', w') =>
              ψ.ofLp (f i₁', v', w') + φ.ofLp (f i₁', v', w') :
              ValueState ι₁ (BitString b) A.Work) =
              (WithLp.toLp 2 fun (i₁', v', w') => ψ.ofLp (f i₁', v', w')) +
              (WithLp.toLp 2 fun (i₁', v', w') => φ.ofLp (f i₁', v', w')) := rfl
          rw [hadd, map_add]; rfl
        · rfl
      map_smul' := fun c ψ => by
        ext ⟨i₂, v, w⟩
        dsimp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs with h
        · have hsmul : (WithLp.toLp 2 fun (i₁', v', w') => c * ψ.ofLp (f i₁', v', w') :
              ValueState ι₁ (BitString b) A.Work) =
              c • (WithLp.toLp 2 fun (i₁', v', w') => ψ.ofLp (f i₁', v', w')) := rfl
          rw [hsmul, map_smul]; rfl
        · rfl
      norm_map' := fun ψ => by
        have hsq : ‖(WithLp.toLp 2 fun (i₂, v, w) =>
            if h : ∃ i₁ : ι₁, f i₁ = i₂ then
              (U (WithLp.toLp 2 fun (i₁', v', w') => ψ.ofLp (f i₁', v', w'))).ofLp
                (Classical.choose h, v, w)
            else ψ.ofLp (i₂, v, w) : ValueState ι₂ (BitString b) A.Work)‖ ^ 2 = ‖ψ‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq]
          rw [← sum_filter_add_sum_filter_not (s := univ)
            (p := fun p : ι₂ × BitString b × A.Work => ∃ i₁, f i₁ = p.1)]
          rw [← sum_filter_add_sum_filter_not (s := univ)
            (p := fun p : ι₂ × BitString b × A.Work => ∃ i₁, f i₁ = p.1)
            (f := fun p => ‖ψ.ofLp p‖ ^ 2)]
          congr 1
          · let emb : (ι₁ × BitString b × A.Work) ↪ (ι₂ × BitString b × A.Work) :=
              ⟨fun (i₁, v, w) => (f i₁, v, w),
                fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h => by
                  simp only [Prod.mk.injEq] at h
                  exact Prod.ext (hf h.1) (Prod.ext h.2.1 h.2.2)⟩
            have hrange : (univ.filter fun p : ι₂ × BitString b × A.Work => ∃ i₁, f i₁ = p.1) =
                univ.map emb := by
              ext ⟨i₂, v, w⟩
              simp only [mem_filter, mem_univ, true_and, mem_map]
              exact ⟨fun ⟨i₁, hi⟩ => ⟨(i₁, v, w), by simp [emb, hi]⟩,
                fun ⟨⟨i₁, _, _⟩, h⟩ => ⟨i₁, (Prod.mk.inj h).1⟩⟩
            rw [hrange, sum_map, sum_map]
            have h1 : ∑ x : ι₁ × BitString b × A.Work,
                ‖(if h : ∃ i₁, f i₁ = (emb x).1 then
                    (U (WithLp.toLp 2 fun (i₁', v', w') => ψ.ofLp (f i₁', v', w'))).ofLp
                      (Classical.choose h, (emb x).2.1, (emb x).2.2)
                  else ψ.ofLp (emb x))‖ ^ 2 =
                ‖U (WithLp.toLp 2 fun (i₁', v', w') => ψ.ofLp (f i₁', v', w'))‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              refine sum_congr rfl fun ⟨i₁, v, w⟩ _ => ?_
              have hex : ∃ i₁', f i₁' = f i₁ := ⟨i₁, rfl⟩
              have hch : Classical.choose hex = i₁ := hf (Classical.choose_spec hex)
              change ‖(if h : ∃ i₁', f i₁' = f i₁ then
                  (U (WithLp.toLp 2 fun (i₁', v', w') => ψ.ofLp (f i₁', v', w'))).ofLp
                    (Classical.choose h, v, w)
                else ψ.ofLp (f i₁, v, w))‖ ^ 2 = _
              simp only [hex, ↓reduceDIte, hch]
            rw [h1, U.norm_map, EuclideanSpace.norm_sq_eq]
            rfl
          · refine sum_congr rfl fun p hp => ?_
            have hnot : ¬ ∃ i₁, f i₁ = p.1 := (mem_filter.mp hp).2
            simp [hnot]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  refine
    { Work := A.Work
      queries := A.queries
      init := embed A.init
      norm_init := ?_
      unitaries := fun t => liftIso (A.unitaries t)
      readout := fun (i₂, v, w) =>
        if h : ∃ i₁ : ι₁, f i₁ = i₂ then A.readout (Classical.choose h, v, w) else defaultOut }
  · have hsq : ‖embed A.init‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      let emb : (ι₁ × BitString b × A.Work) ↪ (ι₂ × BitString b × A.Work) :=
        ⟨fun (i₁, v, w) => (f i₁, v, w),
          fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h => by
            simp only [Prod.mk.injEq] at h
            exact Prod.ext (hf h.1) (Prod.ext h.2.1 h.2.2)⟩
      rw [← sum_filter_add_sum_filter_not (s := univ)
        (p := fun p : ι₂ × BitString b × A.Work => ∃ i₁, f i₁ = p.1)]
      have hzero : ∑ p ∈ univ.filter (fun p : ι₂ × BitString b × A.Work => ¬ ∃ i₁, f i₁ = p.1),
          ‖(embed A.init).ofLp p‖ ^ 2 = 0 :=
        sum_eq_zero fun ⟨i₂, v, w⟩ hp => by
          have hnot : ¬ ∃ i₁, f i₁ = i₂ := (mem_filter.mp hp).2
          simp [embed, hnot]
      rw [hzero, add_zero]
      have hrange : (univ.filter fun p : ι₂ × BitString b × A.Work => ∃ i₁, f i₁ = p.1) =
          univ.map emb := by
        ext ⟨i₂, v, w⟩
        simp only [mem_filter, mem_univ, true_and, mem_map]
        exact ⟨fun ⟨i₁, hi⟩ => ⟨(i₁, v, w), by simp [emb, hi]⟩,
          fun ⟨⟨i₁, _, _⟩, h⟩ => ⟨i₁, (Prod.mk.inj h).1⟩⟩
      rw [hrange, sum_map]
      have h1 : ∑ x : ι₁ × BitString b × A.Work, ‖(embed A.init).ofLp (emb x)‖ ^ 2 =
          ‖A.init‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine sum_congr rfl fun ⟨i₁, v, w⟩ _ => ?_
        have hex : ∃ i₁', f i₁' = f i₁ := ⟨i₁, rfl⟩
        have hch : Classical.choose hex = i₁ := hf (Classical.choose_spec hex)
        change ‖(if h : ∃ i₁', f i₁' = f i₁ then
            A.init.ofLp (Classical.choose h, v, w) else 0)‖ ^ 2 = _
        simp only [hex, ↓reduceDIte, hch]
      rw [h1, A.norm_init, one_pow]
    nlinarith [norm_nonneg (embed A.init)]

@[simp] theorem ValueAlg.queries_reindexOracle {ι₁ ι₂ D α : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {b : ℕ} {enc : D ↪ BitString b} (f : ι₁ → ι₂) (hf : Function.Injective f)
    (A : ValueAlg ι₁ D b enc α) (defaultOut : α) :
    (A.reindexOracle f hf defaultOut).queries = A.queries := by
  unfold ValueAlg.reindexOracle; rfl

theorem ValueAlg.prob_reindexOracle {ι₁ ι₂ D α : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {b : ℕ} {enc : D ↪ BitString b} (f : ι₁ → ι₂) (hf : Function.Injective f)
    (A : ValueAlg ι₁ D b enc α) (defaultOut : α) (H : ι₂ → D)
    (P : α → Prop) [DecidablePred P] :
    (A.reindexOracle f hf defaultOut).prob H P = A.prob (H ∘ f) P := by
  classical
  let embed : ValueState ι₁ (BitString b) A.Work → ValueState ι₂ (BitString b) A.Work := fun ψ =>
    WithLp.toLp 2 fun (i₂, v, w) =>
      if h : ∃ i₁ : ι₁, f i₁ = i₂ then ψ.ofLp (Classical.choose h, v, w) else 0
  have hstate : ∀ t : ℕ,
      runValue (xorStep enc) (A.reindexOracle f hf defaultOut).unitaries
        (A.reindexOracle f hf defaultOut).init H t =
      embed (runValue (xorStep enc) A.unitaries A.init (H ∘ f) t) := by
    intro t
    induction t with
    | zero =>
      ext ⟨i₂, v, w⟩
      have harg : (WithLp.toLp 2 fun (i₁', v', w') =>
            (embed A.init).ofLp (f i₁', v', w') : ValueState ι₁ (BitString b) A.Work) = A.init := by
        ext ⟨i₁', v', w'⟩
        have hex : ∃ i₁'', f i₁'' = f i₁' := ⟨i₁', rfl⟩
        have hch : Classical.choose hex = i₁' := hf (Classical.choose_spec hex)
        change (if h' : ∃ i₁'', f i₁'' = f i₁' then
            A.init.ofLp (Classical.choose h', v', w') else 0) = _
        simp only [hex, ↓reduceDIte, hch]
      change (if h : ∃ i₁, f i₁ = i₂ then
          (A.unitaries 0 (WithLp.toLp 2 fun (i₁', v', w') =>
            (embed A.init).ofLp (f i₁', v', w'))).ofLp (Classical.choose h, v, w)
        else (embed A.init).ofLp (i₂, v, w)) =
        (if h : ∃ i₁, f i₁ = i₂ then (A.unitaries 0 A.init).ofLp (Classical.choose h, v, w) else 0)
      split_ifs with h
      · rw [harg]
      · simp [embed, h]
    | succ t ih =>
      rw [runValue, ih, runValue]
      set ψ := runValue (xorStep enc) A.unitaries A.init (H ∘ f) t
      change (WithLp.toLp 2 _ : ValueState ι₂ (BitString b) A.Work) = embed _
      ext ⟨i₂, v, w⟩
      have harg : (WithLp.toLp 2 fun (i₁', v', w') =>
            (valueOracle (xorStep enc) H (embed ψ)).ofLp (f i₁', v', w') :
            ValueState ι₁ (BitString b) A.Work) =
          valueOracle (xorStep enc) (H ∘ f) ψ := by
        ext ⟨i₁', v', w'⟩
        simp only [valueOracle_apply, Function.comp_apply]
        have hv : (WithLp.toLp 2 fun v'' : BitString b => (embed ψ).ofLp (f i₁', v'', w') :
            EuclideanSpace ℂ (BitString b)) =
            WithLp.toLp 2 fun v'' : BitString b => ψ.ofLp (i₁', v'', w') := by
          ext v''
          have hex : ∃ i₁'', f i₁'' = f i₁' := ⟨i₁', rfl⟩
          have hch : Classical.choose hex = i₁' := hf (Classical.choose_spec hex)
          change (if h' : ∃ i₁'', f i₁'' = f i₁' then
              ψ.ofLp (Classical.choose h', v'', w') else 0) = _
          simp only [hex, ↓reduceDIte, hch]
        rw [hv]
      change (if h : ∃ i₁, f i₁ = i₂ then
          (A.unitaries (t + 1) (WithLp.toLp 2 fun (i₁', v', w') =>
            (valueOracle (xorStep enc) H (embed ψ)).ofLp (f i₁', v', w'))).ofLp
              (Classical.choose h, v, w)
        else (valueOracle (xorStep enc) H (embed ψ)).ofLp (i₂, v, w)) =
        (if h : ∃ i₁, f i₁ = i₂ then
          (A.unitaries (t + 1) (valueOracle (xorStep enc) (H ∘ f) ψ)).ofLp
            (Classical.choose h, v, w)
        else 0)
      split_ifs with h
      · rw [harg]
      · rw [valueOracle_apply]
        have hz : (WithLp.toLp 2 fun v'' : BitString b => (embed ψ).ofLp (i₂, v'', w) :
            EuclideanSpace ℂ (BitString b)) = 0 := by
          ext v''
          change (if h' : ∃ i₁, f i₁ = i₂ then
              ψ.ofLp (Classical.choose h', v'', w) else 0) = 0
          simp only [h, ↓reduceDIte]
        rw [hz, map_zero]; rfl
  have hfinal := hstate A.queries
  rw [ValueAlg.prob_eq_measureProb, ValueAlg.prob_eq_measureProb,
    ValueAlg.finalState_eq_runValue, ValueAlg.finalState_eq_runValue]
  unfold measureProb
  rw [queries_reindexOracle, sum_filter, sum_filter]
  change (∑ p : ι₂ × BitString b × A.Work,
      if P ((A.reindexOracle f hf defaultOut).readout p) then
        ‖(runValue (xorStep enc) (A.reindexOracle f hf defaultOut).unitaries
          (A.reindexOracle f hf defaultOut).init H A.queries).ofLp p‖ ^ 2
      else 0) =
    ∑ p : ι₁ × BitString b × A.Work,
      if P (A.readout p) then
        ‖(runValue (xorStep enc) A.unitaries A.init (H ∘ f) A.queries).ofLp p‖ ^ 2
      else 0
  have hrew : (∑ p : ι₂ × BitString b × A.Work,
      if P ((A.reindexOracle f hf defaultOut).readout p) then
        ‖(runValue (xorStep enc) (A.reindexOracle f hf defaultOut).unitaries
          (A.reindexOracle f hf defaultOut).init H A.queries).ofLp p‖ ^ 2
      else 0) =
    ∑ p : ι₂ × BitString b × A.Work,
      if P ((A.reindexOracle f hf defaultOut).readout p) then
        ‖(embed (runValue (xorStep enc) A.unitaries A.init (H ∘ f) A.queries)).ofLp p‖ ^ 2
      else 0 := by
    refine sum_congr rfl fun p _ => ?_
    by_cases hP : P ((A.reindexOracle f hf defaultOut).readout p)
    · simp only [hP, ↓reduceIte]
      exact congrArg (fun φ : ValueState ι₂ (BitString b) A.Work => ‖φ.ofLp p‖ ^ 2) hfinal
    · simp only [hP, ↓reduceIte]
  rw [hrew]
  let emb : (ι₁ × BitString b × A.Work) ↪ (ι₂ × BitString b × A.Work) :=
    ⟨fun (i₁, v, w) => (f i₁, v, w),
      fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (hf h.1) (Prod.ext h.2.1 h.2.2)⟩
  rw [← sum_filter_add_sum_filter_not (s := univ)
    (p := fun p : ι₂ × BitString b × A.Work => ∃ i₁, f i₁ = p.1)]
  have hzero : ∑ p ∈ univ.filter (fun p : ι₂ × BitString b × A.Work => ¬ ∃ i₁, f i₁ = p.1),
      (if P ((A.reindexOracle f hf defaultOut).readout p) then
        ‖(embed (runValue (xorStep enc) A.unitaries A.init (H ∘ f) A.queries)).ofLp p‖ ^ 2
      else 0) = 0 :=
    sum_eq_zero fun ⟨i₂, v, w⟩ hp => by
      have hnot : ¬ ∃ i₁, f i₁ = i₂ := (mem_filter.mp hp).2
      simp [embed, hnot]
  rw [hzero, add_zero]
  have hrange : (univ.filter fun p : ι₂ × BitString b × A.Work => ∃ i₁, f i₁ = p.1) =
      univ.map emb := by
    ext ⟨i₂, v, w⟩
    simp only [mem_filter, mem_univ, true_and, mem_map]
    exact ⟨fun ⟨i₁, hi⟩ => ⟨(i₁, v, w), by simp [emb, hi]⟩,
      fun ⟨⟨i₁, _, _⟩, h⟩ => ⟨i₁, (Prod.mk.inj h).1⟩⟩
  rw [hrange, sum_map]
  refine sum_congr rfl fun ⟨i₁, v, w⟩ _ => ?_
  have hex : ∃ i₁', f i₁' = f i₁ := ⟨i₁, rfl⟩
  have hch : Classical.choose hex = i₁ := hf (Classical.choose_spec hex)
  change (if P (if h : ∃ i₁', f i₁' = f i₁ then A.readout (Classical.choose h, v, w)
      else defaultOut) then
      ‖(if h : ∃ i₁', f i₁' = f i₁ then
        (runValue (xorStep enc) A.unitaries A.init (H ∘ f) A.queries).ofLp
          (Classical.choose h, v, w) else 0)‖ ^ 2
    else 0) = _
  simp only [hex, ↓reduceDIte, hch]

end OracleEncoding

/-! ### Verification, Direct Search & Step 1 (Case Detection) -/

section SubroutinesPart1

variable {Alph : Type} [Fintype Alph] [DecidableEq Alph]

/-- Verify whether `A[i, i + m - 1]` matches `B` by searching for a mismatch over `Fin m`:
returns `true` with probability `1` when matching, and with probability `≤ δ` when mismatching,
in `O(√m · (log(1 / δ) + 1))` queries. -/
noncomputable def verifyMatchAtAlg {n m : ℕ} (hm : 0 < m) (i : ℕ) (hi : i + m ≤ n) (δ : ℝ) :
    ValueAlg (Fin n ⊕ Fin m) (Option Alph) (alphBits Alph) (alphEnc Alph) Bool :=
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, hm⟩⟩
  let mRange := max 10 (4 * (Nat.sqrt m + 2))
  have hmRange : 0 < mRange := by unfold mRange; omega
  let hit := groverHitVal2 (enc := alphEnc Alph) hm hmRange
    (fun j : Fin m => Sum.inl ⟨i + j.1, by omega⟩)
    (fun j : Fin m => Sum.inr j)
    (fun _ d₁ d₂ => mismatchBool d₁ d₂)
  (repeatFind hit (·.isSome) (searchReps (2 * δ))).map Option.isNone

theorem queries_verifyMatchAtAlg {n m : ℕ} (hm : 0 < m) (i : ℕ) (hi : i + m ≤ n) (δ : ℝ) :
    (verifyMatchAtAlg (Alph := Alph) hm i hi δ).queries ≤
      searchReps (2 * δ) * (4 * max 10 (4 * (Nat.sqrt m + 2))) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, hm⟩⟩
  unfold verifyMatchAtAlg
  rw [ValueAlg.queries_map]
  refine (queries_repeatFind _ (fun o : Option (Fin m) => o.isSome) _).trans ?_
  rw [queries_groverHitVal2]

theorem verifyMatchAtAlg_spec {n m : ℕ} (hm : 0 < m) (i : ℕ) (hi : i + m ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (A : Fin n → Option Alph) (B : Fin m → Option Alph) :
    (matchesAt A B i hi →
      (verifyMatchAtAlg (Alph := Alph) hm i hi δ).prob (inputTable A B) (· = true) = 1) ∧
    (¬ matchesAt A B i hi →
      (verifyMatchAtAlg (Alph := Alph) hm i hi δ).prob (inputTable A B) (· = true) ≤ δ) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, hm⟩⟩
  let mRange := max 10 (4 * (Nat.sqrt m + 2))
  have hmRange : 0 < mRange := by unfold mRange; omega
  let hit : ValueAlg (Fin n ⊕ Fin m) (Option Alph) (alphBits Alph) (alphEnc Alph)
      (Option (Fin m)) :=
    groverHitVal2 (enc := alphEnc Alph) hm hmRange
      (fun j : Fin m => Sum.inl ⟨i + j.1, by omega⟩)
      (fun j : Fin m => Sum.inr j)
      (fun _ d₁ d₂ => mismatchBool d₁ d₂)
  have hwt_eq : weight (fun j : Fin m =>
      mismatchBool (inputTable A B (Sum.inl ⟨i + j.1, by omega⟩))
        (inputTable A B (Sum.inr j))) = mismatchCount (subword A i hi) B := by
    rw [mismatchCount_eq_card]; unfold weight; congr 1
  have hprob_eq :
      (verifyMatchAtAlg (Alph := Alph) hm i hi δ).prob (inputTable A B) (· = true) =
        (repeatFind hit (·.isSome) (searchReps (2 * δ))).prob (inputTable A B) (· = none) := by
    unfold verifyMatchAtAlg
    rw [ValueAlg.prob_map]
    exact ValueAlg.prob_congr _ _ fun o => by cases o <;> simp
  rw [hprob_eq, prob_repeatFind_none, groverHitVal2_prob_some, hwt_eq]
  refine ⟨?_, ?_⟩
  · intro hmatch
    have h0 : mismatchCount (subword A i hi) B = 0 := (mismatchCount_eq_zero_iff _ _).mpr hmatch
    rw [h0]
    simp [avgSinSq_zero, searchAngle_zero]
  · intro hnomatch
    have hpos : 1 ≤ mismatchCount (subword A i hi) B := by
      by_contra h
      exact hnomatch ((mismatchCount_eq_zero_iff _ _).mp (by omega))
    have hmt : 4 * Real.sqrt ((m : ℝ) / mismatchCount (subword A i hi) B) ≤ mRange := by
      have h1 : Real.sqrt ((m : ℝ) / mismatchCount (subword A i hi) B) ≤ Real.sqrt m :=
        Real.sqrt_le_sqrt (div_le_self (Nat.cast_nonneg m) (by exact_mod_cast hpos))
      have h2 := four_sqrt_div_le_stageRange m 1 le_rfl
      simp only [Nat.div_one, Nat.cast_one, div_one] at h2
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans h2
    have hge : (32 / 100 : ℝ) ≤
        avgSinSq mRange (searchAngle m (mismatchCount (subword A i hi) B)) :=
      avgSinSq_ge_of_weight_ge hm hpos (mismatchCount_le _ _) (le_max_left _ _) hmt
    have hR_ge : 4 * (Real.log (2 / (2 * δ)) + 1) ≤ (searchReps (2 * δ) : ℝ) :=
      le_searchReps (2 * δ)
    have hlog_pos : 0 < Real.log (2 / (2 * δ)) := by
      refine Real.log_pos ?_; rw [one_lt_div (by positivity)]; linarith
    have hbase : 1 - avgSinSq mRange (searchAngle m (mismatchCount (subword A i hi) B)) ≤
        Real.exp (-(32 / 100 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(32 / 100 : ℝ))]
    have hle1 : avgSinSq mRange (searchAngle m (mismatchCount (subword A i hi) B)) ≤ 1 := by
      have hmR' : (0 : ℝ) < mRange := Nat.cast_pos.mpr hmRange
      rw [avgSinSq_eq_div_sum, div_le_one hmR']
      calc ∑ j ∈ range mRange,
              Real.sin ((2 * ↑j + 1) * searchAngle m (mismatchCount (subword A i hi) B)) ^ 2
          ≤ ∑ _j ∈ range mRange, (1 : ℝ) := sum_le_sum fun j _ => by
              nlinarith [Real.sin_sq_add_cos_sq ((2 * (j : ℝ) + 1) *
                searchAngle m (mismatchCount (subword A i hi) B)),
                sq_nonneg (Real.cos ((2 * (j : ℝ) + 1) *
                searchAngle m (mismatchCount (subword A i hi) B)))]
        _ = mRange := by simp
    calc (1 - avgSinSq mRange (searchAngle m (mismatchCount (subword A i hi) B))) ^
            searchReps (2 * δ)
        ≤ Real.exp (-(32 / 100 : ℝ)) ^ searchReps (2 * δ) :=
          pow_le_pow_left₀ (by linarith) hbase _
      _ = Real.exp (-((searchReps (2 * δ) : ℝ) * (32 / 100))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log (2 / (2 * δ))) := Real.exp_le_exp.mpr (by linarith)
      _ = δ := by
          rw [Real.exp_neg, Real.exp_log (by positivity), show (2 : ℝ) / (2 * δ) =
            δ⁻¹ by field_simp,
            inv_inv]

/-- Helper: inner error budget ensuring `searchSubroutine` over `M` indices keeps total bad-output
probability at most `δ / 2` (and strictly `< 1 / 4`). -/
noncomputable def innerErrBudget (M : ℕ) (δ : ℝ) : ℝ :=
  δ / (2 * ((searchReps δ : ℝ) * ((2 * (searchAmpBound M : ℝ)) ^ 2) + 2))

theorem innerErrBudget_eq (M : ℕ) (δ : ℝ) :
    innerErrBudget M δ =
      δ / (2 * ((searchReps δ : ℝ) * ((2 * (searchAmpBound M : ℝ)) ^ 2) + 2)) := by
  unfold innerErrBudget; rfl

theorem innerErrBudget_pos (M : ℕ) {δ : ℝ} (hδ0 : 0 < δ) : 0 < innerErrBudget M δ := by
  unfold innerErrBudget; positivity

theorem innerErrBudget_lt_quarter (M : ℕ) {δ : ℝ} (hδ1 : δ < 1) :
    innerErrBudget M δ < 1 / 4 := by
  unfold innerErrBudget
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  have hnn : 0 ≤ (searchReps δ : ℝ) * ((2 * (searchAmpBound M : ℝ)) ^ 2) := by positivity
  linarith

theorem innerErrBudget_mul_le (M : ℕ) {δ : ℝ} (hδ0 : 0 < δ) :
    (searchReps δ : ℝ) * ((2 * (searchAmpBound M : ℝ)) ^ 2) * innerErrBudget M δ ≤ δ / 2 := by
  unfold innerErrBudget
  set K := (searchReps δ : ℝ) * ((2 * (searchAmpBound M : ℝ)) ^ 2)
  have hK : 0 ≤ K := by positivity
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Direct 2-level Grover search over all `n - m + 1` offsets (used for the trivial boundary
regime `k < 2 ∨ m ≤ k` where `O(m) ≤ O(√(m k))`). -/
noncomputable def directSearchAlg {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) (δ : ℝ) :
    ValueAlg (Fin n ⊕ Fin m) (Option Alph) (alphBits Alph) (alphEnc Alph) Bool :=
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, hm⟩⟩
  let M := n - m + 1
  have hM : 0 < M := Nat.succ_pos _
  let ε := innerErrBudget M δ
  (searchSubroutine M hM (fun i : Fin M => verifyMatchAtAlg hm i.1 (by omega) ε) δ).map
    Option.isSome

theorem queries_directSearchAlg_nat {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) (δ : ℝ) :
    (directSearchAlg (Alph := Alph) hm hmn δ).queries ≤
      searchReps δ * (2 * searchAmpBound (n - m + 1)) *
        (searchReps (2 * innerErrBudget (n - m + 1) δ) *
          (4 * max 10 (4 * (Nat.sqrt m + 2)))) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, hm⟩⟩
  unfold directSearchAlg
  rw [ValueAlg.queries_map]
  refine (queries_searchSubroutine (n - m + 1) (Nat.succ_pos _) _ δ).trans ?_
  refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) ?_
  refine Finset.sup_le fun i _ => queries_verifyMatchAtAlg hm i.1 (by omega) _

theorem directSearchAlg_spec {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Fin n → Option Alph) (B : Fin m → Option Alph) :
    (HasWildcardMatch A B →
      1 - δ ≤ (directSearchAlg (Alph := Alph) hm hmn δ).prob (inputTable A B) (· = true)) ∧
    (¬ HasWildcardMatch A B →
      (directSearchAlg (Alph := Alph) hm hmn δ).prob (inputTable A B) (· = true) ≤ δ) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, hm⟩⟩
  set M := n - m + 1
  have hM : 0 < M := Nat.succ_pos _
  set ε := innerErrBudget M δ
  have hε0 : 0 < ε := innerErrBudget_pos M hδ0
  have hε1 : ε < 1 / 2 := lt_trans (innerErrBudget_lt_quarter M hδ1) (by norm_num)
  obtain ⟨hbad, hcomp⟩ := searchSubroutine_spec hM
    (fun i : Fin M => verifyMatchAtAlg (Alph := Alph) hm i.1 (by omega) ε) hδ0 hδ1 (inputTable A B)
  refine ⟨?_, ?_⟩
  · intro hmatch
    obtain ⟨i, hi⟩ := (hasWildcardMatch_iff_fin hmn A B).mp hmatch
    have h1 : (1 / 2 : ℝ) ≤
        (verifyMatchAtAlg (Alph := Alph) hm i.1 (by omega) ε).prob (inputTable A B) (· = true) := by
      rw [(verifyMatchAtAlg_spec hm i.1 (by omega) hε0 hε1 A B).1 hi]; norm_num
    have hnone := hcomp ⟨i, h1⟩
    unfold directSearchAlg
    rw [ValueAlg.prob_map]
    have hcompl := ValueAlg.prob_compl
      (searchSubroutine M hM (fun j : Fin M => verifyMatchAtAlg hm j.1 (by omega) ε) δ)
      (inputTable A B) (· = none)
    have hcongr := ValueAlg.prob_congr
      (searchSubroutine M hM (fun j : Fin M => verifyMatchAtAlg hm j.1 (by omega) ε) δ)
      (inputTable A B) (P := fun o => o.isSome = true) (Q := fun o => ¬ o = none)
      (fun o => by cases o <;> simp)
    linarith
  · intro hnomatch
    unfold directSearchAlg
    rw [ValueAlg.prob_map]
    have hcongr := ValueAlg.prob_congr
      (searchSubroutine M hM (fun j : Fin M => verifyMatchAtAlg hm j.1 (by omega) ε) δ)
      (inputTable A B) (P := fun o => o.isSome = true)
      (Q := fun o => ∃ i, o = some i ∧ True) (fun o => by cases o <;> simp)
    have hle := hbad (fun _ => True) ε hε0.le fun i _ =>
      (verifyMatchAtAlg_spec hm i.1 (by omega) hε0 hε1 A B).2
        (fun hm_i => hnomatch ⟨i.1, by omega, hm_i⟩)
    linarith [innerErrBudget_mul_le M hδ0]

/-- **Step 1 — Case Detection (`detectCaseAlg`, `main.tex:218`)**:
For `2 ≤ k < m`, searches `1 ≤ d < k` for a shift with `shiftSum B d ≤ 3 * k` (using Observation
3.1 with gap `[3k, 6k]`). Outputs `some d'` (shift `d = d'.1 + 1`) certifying Case 2, or `none`
certifying Case 1. -/
noncomputable def detectCaseAlg {n m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m) (δ : ℝ) :
    ValueAlg (Fin n ⊕ Fin m) (Option Alph) (alphBits Alph) (alphEnc Alph) (Option (Fin (k - 1))) :=
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  let M := k - 1
  have hM : 0 < M := by omega
  let ε := innerErrBudget M δ
  searchSubroutine M hM (fun d' : Fin M =>
    let d := d'.1 + 1
    have hmd : 0 < m - d := by omega
    if h3k : 3 * k ≤ m - d then
      (thresholdTestVal2 (enc := alphEnc Alph) hmd
        (fun j : Fin (m - d) => Sum.inr ⟨j.1, by omega⟩)
        (fun j : Fin (m - d) => Sum.inr ⟨j.1 + d, by omega⟩)
        (fun _ d₁ d₂ => shiftPairBool d₁ d₂)
        ((3 * k : ℕ) : ℝ) (by exact_mod_cast (show 0 < 3 * k by omega)) ε).map (!·)
    else ValueAlg.pure true) δ

theorem queries_detectCaseAlg_nat {n m k : ℕ} [Nonempty (Fin n ⊕ Fin m)]
    (hk2 : 2 ≤ k) (hkm : k < m) (δ : ℝ) :
    (detectCaseAlg (Alph := Alph) (n := n) hk2 hkm δ).queries ≤
      searchReps δ * (2 * searchAmpBound (k - 1)) *
        (univ.sup fun d' : Fin (k - 1) =>
          (if h3k : 3 * k ≤ m - (d'.1 + 1) then
            (thresholdTestVal2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph)
              (show 0 < m - (d'.1 + 1) by omega)
              (fun j : Fin (m - (d'.1 + 1)) => Sum.inr ⟨j.1, by omega⟩)
              (fun j : Fin (m - (d'.1 + 1)) => Sum.inr ⟨j.1 + (d'.1 + 1), by omega⟩)
              (fun _ d₁ d₂ => shiftPairBool d₁ d₂)
              ((3 * k : ℕ) : ℝ) (by exact_mod_cast (show 0 < 3 * k by omega))
              (innerErrBudget (k - 1) δ)).map (!·)
          else ValueAlg.pure true).queries) := by
  unfold detectCaseAlg
  refine (queries_searchSubroutine (k - 1) (by omega) _ δ).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem detectCaseAlg_spec {n m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Fin n → Option Alph) (B : Fin m → Option Alph) :
    1 - δ ≤ (detectCaseAlg (Alph := Alph) (n := n) hk2 hkm δ).prob (inputTable A B)
      (fun o => (o = none → ∀ d : Fin k, 1 ≤ d.1 → 3 * k ≤ shiftSum B d.1) ∧
        (∀ d' : Fin (k - 1), o = some d' → shiftSum B (d'.1 + 1) ≤ 6 * k)) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  set M := k - 1
  have hM : 0 < M := by omega
  set ε := innerErrBudget M δ
  have hε0 : 0 < ε := innerErrBudget_pos M hδ0
  have hε1 : ε < 1 / 4 := innerErrBudget_lt_quarter M hδ1
  let B_sub : Fin M → ValueAlg (Fin n ⊕ Fin m) (Option Alph) (alphBits Alph) (alphEnc Alph) Bool :=
    fun d' =>
      let d := d'.1 + 1
      have hmd : 0 < m - d := by omega
      if h3k : 3 * k ≤ m - d then
        (thresholdTestVal2 (enc := alphEnc Alph) hmd
          (fun j : Fin (m - d) => Sum.inr ⟨j.1, by omega⟩)
          (fun j : Fin (m - d) => Sum.inr ⟨j.1 + d, by omega⟩)
          (fun _ d₁ d₂ => shiftPairBool d₁ d₂)
          ((3 * k : ℕ) : ℝ) (by exact_mod_cast (show 0 < 3 * k by omega)) ε).map (!·)
      else ValueAlg.pure true
  obtain ⟨hbad, hcomp⟩ := searchSubroutine_spec hM B_sub hδ0 hδ1 (inputTable A B)
  -- Helper: weight of the lifted 2-lookup predicate equals `shiftSum B d`.
  have hwt (d' : Fin M) :
      weight (fun j : Fin (m - (d'.1 + 1)) =>
        shiftPairBool (inputTable A B (Sum.inr ⟨j.1, by omega⟩))
          (inputTable A B (Sum.inr ⟨j.1 + (d'.1 + 1), by omega⟩))) = shiftSum B (d'.1 + 1) := by
    rw [shiftSum_eq_card]; unfold weight; congr 1
  -- Bad event 1: returning `some d'` with `shiftSum B (d'.1 + 1) > 6 * k` has prob `≤ δ / 2`.
  have hbad_some :
      (searchSubroutine M hM B_sub δ).prob (inputTable A B)
        (fun o => ∃ d', o = some d' ∧ 6 * k < shiftSum B (d'.1 + 1)) ≤ δ / 2 := by
    have hle := hbad (fun d' => 6 * k < shiftSum B (d'.1 + 1)) ε hε0.le fun d' hd' => by
      dsimp only [B_sub]
      split_ifs with h3k
      · rw [ValueAlg.prob_map]
        have hspec := (thresholdTestVal2_spec (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph)
          (show 0 < m - (d'.1 + 1) by omega)
          (fun j : Fin (m - (d'.1 + 1)) => Sum.inr ⟨j.1, by omega⟩)
          (fun j : Fin (m - (d'.1 + 1)) => Sum.inr ⟨j.1 + (d'.1 + 1), by omega⟩)
          (fun _ d₁ d₂ => shiftPairBool d₁ d₂)
          (β := ((3 * k : ℕ) : ℝ)) (by exact_mod_cast (show 0 < 3 * k by omega))
          (by exact_mod_cast h3k) hε0 (by linarith)).2.2 (inputTable A B)
          (by
            rw [hwt d']
            have hcast : (6 * k : ℝ) < shiftSum B (d'.1 + 1) := by exact_mod_cast hd'
            push_cast; linarith)
        have hc := ValueAlg.prob_compl
          (thresholdTestVal2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph)
            (show 0 < m - (d'.1 + 1) by omega)
            (fun j : Fin (m - (d'.1 + 1)) => Sum.inr ⟨j.1, by omega⟩)
            (fun j : Fin (m - (d'.1 + 1)) => Sum.inr ⟨j.1 + (d'.1 + 1), by omega⟩)
            (fun _ d₁ d₂ => shiftPairBool d₁ d₂)
            ((3 * k : ℕ) : ℝ) (by exact_mod_cast (show 0 < 3 * k by omega)) ε)
          (inputTable A B) (· = true)
        have hcongr := ValueAlg.prob_congr
          (thresholdTestVal2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph)
            (show 0 < m - (d'.1 + 1) by omega)
            (fun j : Fin (m - (d'.1 + 1)) => Sum.inr ⟨j.1, by omega⟩)
            (fun j : Fin (m - (d'.1 + 1)) => Sum.inr ⟨j.1 + (d'.1 + 1), by omega⟩)
            (fun _ d₁ d₂ => shiftPairBool d₁ d₂)
            ((3 * k : ℕ) : ℝ) (by exact_mod_cast (show 0 < 3 * k by omega)) ε)
          (inputTable A B) (P := fun b : Bool => (!b) = true) (Q := fun b => ¬ b = true)
          (fun b => by cases b <;> simp)
        linarith
      · have hle_md := shiftSum_le B (d'.1 + 1)
        omega
    exact hle.trans (innerErrBudget_mul_le M hδ0)
  -- Split on whether Case 1 actually holds or some `d` has `shiftSum B d < 3 * k`.
  by_cases hcase1 : ∀ d : Fin k, 1 ≤ d.1 → 3 * k ≤ shiftSum B d.1
  · -- Case 1 holds: `none` is valid, so failure only occurs on `some d'` with `> 6 * k`!
    have hfail : (searchSubroutine M hM B_sub δ).prob (inputTable A B)
        (fun o => ¬ ((o = none → ∀ d : Fin k, 1 ≤ d.1 → 3 * k ≤ shiftSum B d.1) ∧
          (∀ d' : Fin (k - 1), o = some d' → shiftSum B (d'.1 + 1) ≤ 6 * k))) ≤ δ / 2 := by
      refine le_trans (ValueAlg.prob_mono _ _ fun o ho => ?_) hbad_some
      cases o with
      | none => exact (ho ⟨fun _ => hcase1, fun _ h => by simp at h⟩).elim
      | some d' =>
        have hgt : ¬ shiftSum B (d'.1 + 1) ≤ 6 * k := fun hle =>
          ho ⟨fun h => by simp at h, fun d'' hd'' => by cases hd''; exact hle⟩
        exact ⟨d', rfl, by omega⟩
    have hc := ValueAlg.prob_compl (searchSubroutine M hM B_sub δ) (inputTable A B)
      (fun o => (o = none → ∀ d : Fin k, 1 ≤ d.1 → 3 * k ≤ shiftSum B d.1) ∧
        (∀ d' : Fin (k - 1), o = some d' → shiftSum B (d'.1 + 1) ≤ 6 * k))
    change 1 - δ ≤ (searchSubroutine M hM B_sub δ).prob (inputTable A B) _
    linarith
  · -- Case 1 fails: some `d₀` has `shiftSum B d₀ < 3 * k`, so `none` has prob `≤ δ / 2`.
    push Not at hcase1
    obtain ⟨d₀, hd₀1, hd₀lt⟩ := hcase1
    have hsome_good : (1 / 2 : ℝ) ≤ (B_sub ⟨d₀.1 - 1, by omega⟩).prob (inputTable A B) (· =
      true) := by
      dsimp only [B_sub]
      have hd_eq : d₀.1 - 1 + 1 = d₀.1 := by omega
      split_ifs with h3k
      · rw [ValueAlg.prob_map]
        have hspec := (thresholdTestVal2_spec (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph)
          (show 0 < m - (d₀.1 - 1 + 1) by omega)
          (fun j : Fin (m - (d₀.1 - 1 + 1)) => Sum.inr ⟨j.1, by omega⟩)
          (fun j : Fin (m - (d₀.1 - 1 + 1)) => Sum.inr ⟨j.1 + (d₀.1 - 1 + 1), by omega⟩)
          (fun _ d₁ d₂ => shiftPairBool d₁ d₂)
          (β := ((3 * k : ℕ) : ℝ)) (by exact_mod_cast (show 0 < 3 * k by omega))
          (by exact_mod_cast h3k) hε0 (by linarith)).2.1 (inputTable A B)
          (by rw [hwt ⟨d₀.1 - 1, by omega⟩, hd_eq]; exact_mod_cast hd₀lt.le)
        have hc := ValueAlg.prob_compl
          (thresholdTestVal2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph)
            (show 0 < m - (d₀.1 - 1 + 1) by omega)
            (fun j : Fin (m - (d₀.1 - 1 + 1)) => Sum.inr ⟨j.1, by omega⟩)
            (fun j : Fin (m - (d₀.1 - 1 + 1)) => Sum.inr ⟨j.1 + (d₀.1 - 1 + 1), by omega⟩)
            (fun _ d₁ d₂ => shiftPairBool d₁ d₂)
            ((3 * k : ℕ) : ℝ) (by exact_mod_cast (show 0 < 3 * k by omega)) ε)
          (inputTable A B) (· = true)
        have hcongr := ValueAlg.prob_congr
          (thresholdTestVal2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph)
            (show 0 < m - (d₀.1 - 1 + 1) by omega)
            (fun j : Fin (m - (d₀.1 - 1 + 1)) => Sum.inr ⟨j.1, by omega⟩)
            (fun j : Fin (m - (d₀.1 - 1 + 1)) => Sum.inr ⟨j.1 + (d₀.1 - 1 + 1), by omega⟩)
            (fun _ d₁ d₂ => shiftPairBool d₁ d₂)
            ((3 * k : ℕ) : ℝ) (by exact_mod_cast (show 0 < 3 * k by omega)) ε)
          (inputTable A B) (P := fun b : Bool => (!b) = true) (Q := fun b => ¬ b = true)
          (fun b => by cases b <;> simp)
        linarith
      · simp; norm_num
    have hnone_le : (searchSubroutine M hM B_sub δ).prob (inputTable A B) (· = none) ≤ δ / 2 :=
      hcomp ⟨⟨d₀.1 - 1, by omega⟩, hsome_good⟩
    have hfail : (searchSubroutine M hM B_sub δ).prob (inputTable A B)
        (fun o => ¬ ((o = none → ∀ d : Fin k, 1 ≤ d.1 → 3 * k ≤ shiftSum B d.1) ∧
          (∀ d' : Fin (k - 1), o = some d' → shiftSum B (d'.1 + 1) ≤ 6 * k))) ≤ δ := by
      have hmono : (searchSubroutine M hM B_sub δ).prob (inputTable A B)
          (fun o => ¬ ((o = none → ∀ d : Fin k, 1 ≤ d.1 → 3 * k ≤ shiftSum B d.1) ∧
            (∀ d' : Fin (k - 1), o = some d' → shiftSum B (d'.1 + 1) ≤ 6 * k))) ≤
          (searchSubroutine M hM B_sub δ).prob (inputTable A B)
            (fun o => o = none ∨ ∃ d', o = some d' ∧ 6 * k < shiftSum B (d'.1 + 1)) := by
        refine ValueAlg.prob_mono _ _ fun o ho => ?_
        cases o with
        | none => exact Or.inl rfl
        | some d' =>
          have hgt : ¬ shiftSum B (d'.1 + 1) ≤ 6 * k := fun hle =>
            ho ⟨fun h => by simp at h, fun d'' hd'' => by cases hd''; exact hle⟩
          exact Or.inr ⟨d', rfl, by omega⟩
      have hu := ValueAlg.prob_or_le (searchSubroutine M hM B_sub δ) (inputTable A B)
        (· = none) (fun o => ∃ d', o = some d' ∧ 6 * k < shiftSum B (d'.1 + 1))
      linarith
    have hc := ValueAlg.prob_compl (searchSubroutine M hM B_sub δ) (inputTable A B)
      (fun o => (o = none → ∀ d : Fin k, 1 ≤ d.1 → 3 * k ≤ shiftSum B d.1) ∧
        (∀ d' : Fin (k - 1), o = some d' → shiftSum B (d'.1 + 1) ≤ 6 * k))
    change 1 - δ ≤ (searchSubroutine M hM B_sub δ).prob (inputTable A B) _
    linarith

end SubroutinesPart1

/-! ### Step 2a — Case 1 Algorithm (`main.tex:222-241`) -/

section CaseOneSubroutine

variable {Alph : Type} [Fintype Alph] [DecidableEq Alph]

/-- Interval subroutine for Case 1 (`main.tex:239-241`): given a starting offset `base` and
interval length `1 ≤ len ≤ k` with `base + len - 1 + m ≤ n`, finds the unique candidate with
`< k / 2` mismatches (by Lemma 1) via `searchSubroutine` over Observation 3.1 (`β = k / 4`), then
verifies it with `verifyMatchAtAlg`. -/
noncomputable def caseOneIntervalAlg {n m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m)
    (base len : ℕ) (hlen : 0 < len) (hbound : base + (len - 1) + m ≤ n) (δ : ℝ) :
    ValueAlg (Fin n ⊕ Fin m) (Option Alph) (alphBits Alph) (alphEnc Alph) Bool :=
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  let ε := innerErrBudget len δ
  let findCand := searchSubroutine len hlen (fun j : Fin len =>
    (thresholdTestVal2 (enc := alphEnc Alph) (show 0 < m by omega)
      (fun t : Fin m => Sum.inl ⟨base + j.1 + t.1, by omega⟩)
      (fun t : Fin m => Sum.inr t)
      (fun _ d₁ d₂ => mismatchBool d₁ d₂)
      ((k : ℝ) / 4) (by positivity) ε).map (!·)) δ
  findCand.bind fun o =>
    match o with
    | none => ValueAlg.pure false
    | some j => verifyMatchAtAlg (show 0 < m by omega) (base + j.1) (by omega) (δ / 2)

theorem queries_caseOneIntervalAlg_nat {n m k : ℕ} [Nonempty (Fin n ⊕ Fin m)]
    (hk2 : 2 ≤ k) (hkm : k < m)
    (base len : ℕ) (hlen : 0 < len) (hbound : base + (len - 1) + m ≤ n) (δ : ℝ) :
    (caseOneIntervalAlg (Alph := Alph) hk2 hkm base len hlen hbound δ).queries ≤
      searchReps δ * (2 * searchAmpBound len) *
        (univ.sup fun j : Fin len =>
          ((thresholdTestVal2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph)
            (show 0 < m by omega)
            (fun t : Fin m => Sum.inl ⟨base + j.1 + t.1, by omega⟩)
            (fun t : Fin m => Sum.inr t)
            (fun _ d₁ d₂ => mismatchBool d₁ d₂)
            ((k : ℝ) / 4) (by positivity) (innerErrBudget len δ)).map (!·)).queries) +
      searchReps (2 * (δ / 2)) * (4 * max 10 (4 * (Nat.sqrt m + 2))) := by
  unfold caseOneIntervalAlg
  rw [ValueAlg.queries_bind]
  refine Nat.add_le_add ?_ ?_
  · refine (queries_searchSubroutine len hlen _ δ).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  · refine Finset.sup_le fun o _ => ?_
    cases o with
    | none => simp
    | some j =>
      exact queries_verifyMatchAtAlg (show 0 < m by omega) (base + j.1) (by omega) (δ / 2)

theorem caseOneIntervalAlg_spec {n m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m)
    {base len : ℕ} (hlen : 0 < len) (hlenk : len ≤ k) (hbound : base + (len - 1) + m ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Fin n → Option Alph) (B : Fin m → Option Alph)
    (hwc : totalWildcards A B ≤ k)
    (hcase1 : ∀ d : ℕ, 1 ≤ d → d < k → 3 * k ≤ shiftSum B d) :
    ((∃ j : Fin len, matchesAt A B (base + j.1) (by omega)) →
      1 - δ ≤ (caseOneIntervalAlg (Alph := Alph) hk2 hkm base len hlen hbound δ).prob
        (inputTable A B) (· = true)) ∧
    ((∀ j : Fin len, ¬ matchesAt A B (base + j.1) (by omega)) →
      (caseOneIntervalAlg (Alph := Alph) hk2 hkm base len hlen hbound δ).prob
        (inputTable A B) (· = true) ≤ δ) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  set ε := innerErrBudget len δ
  have hε0 : 0 < ε := innerErrBudget_pos len hδ0
  have hε1 : ε < 1 / 4 := innerErrBudget_lt_quarter len hδ1
  have hk4_le : (k : ℝ) / 4 ≤ m := by
    have : (k : ℝ) < m := by exact_mod_cast hkm
    linarith
  let B_sub : Fin len →
    ValueAlg (Fin n ⊕ Fin m) (Option Alph) (alphBits Alph) (alphEnc Alph) Bool :=
    fun j =>
      (thresholdTestVal2 (enc := alphEnc Alph) (show 0 < m by omega)
        (fun t : Fin m => Sum.inl ⟨base + j.1 + t.1, by omega⟩)
        (fun t : Fin m => Sum.inr t)
        (fun _ d₁ d₂ => mismatchBool d₁ d₂)
        ((k : ℝ) / 4) (by positivity) ε).map (!·)
  have hwt (j : Fin len) :
      weight (fun t : Fin m =>
        mismatchBool (inputTable A B (Sum.inl ⟨base + j.1 + t.1, by omega⟩))
          (inputTable A B (Sum.inr t))) =
        mismatchCount (subword A (base + j.1) (by omega)) B := by
    rw [mismatchCount_eq_card]; unfold weight; congr 1
  obtain ⟨hbad, hcomp⟩ := searchSubroutine_spec hlen B_sub hδ0 hδ1 (inputTable A B)
  refine ⟨?_, ?_⟩
  · -- Match exists at `j₀`: by Lemma 1, every `j ≠ j₀` has `≥ k / 2` mismatches!
    rintro ⟨j₀, hj₀⟩
    have hj₀_prob : (1 / 2 : ℝ) ≤ (B_sub j₀).prob (inputTable A B) (· = true) := by
      dsimp only [B_sub]; rw [ValueAlg.prob_map]
      have h0 : mismatchCount (subword A (base + j₀.1) (by omega)) B = 0 :=
        (mismatchCount_eq_zero_iff _ _).mpr hj₀
      have hlo := (thresholdTestVal2_spec (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph)
        (show 0 < m by omega)
        (fun t : Fin m => Sum.inl ⟨base + j₀.1 + t.1, by omega⟩)
        (fun t : Fin m => Sum.inr t) (fun _ d₁ d₂ => mismatchBool d₁ d₂)
        (β := (k : ℝ) / 4) (by positivity) hk4_le hε0 (by linarith)).2.1 (inputTable A B)
        (by rw [hwt j₀, h0, Nat.cast_zero]; positivity)
      have hc := ValueAlg.prob_compl (thresholdTestVal2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph)
        (show 0 < m by omega)
        (fun t : Fin m => Sum.inl ⟨base + j₀.1 + t.1, by omega⟩)
        (fun t : Fin m => Sum.inr t) (fun _ d₁ d₂ => mismatchBool d₁ d₂)
        ((k : ℝ) / 4) (by positivity) ε) (inputTable A B) (· = true)
      have hcongr := ValueAlg.prob_congr
        (thresholdTestVal2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph) (show 0 < m by omega)
          (fun t : Fin m => Sum.inl ⟨base + j₀.1 + t.1, by omega⟩)
          (fun t : Fin m => Sum.inr t) (fun _ d₁ d₂ => mismatchBool d₁ d₂)
          ((k : ℝ) / 4) (by positivity) ε)
        (inputTable A B) (P := fun b : Bool => (!b) = true) (Q := fun b => ¬ b = true)
        (fun b => by cases b <;> simp)
      linarith
    have hnone_le : (searchSubroutine len hlen B_sub δ).prob (inputTable A B) (· = none) ≤ δ / 2 :=
      hcomp ⟨j₀, hj₀_prob⟩
    have hne_le : (searchSubroutine len hlen B_sub δ).prob (inputTable A B)
        (fun o => ∃ j, o = some j ∧ j ≠ j₀) ≤ δ / 2 := by
      refine le_trans (hbad (fun j => j ≠ j₀) ε hε0.le fun j hjne => ?_)
        (innerErrBudget_mul_le len hδ0)
      -- By Lemma 1, since `j₀` has 0 mismatches and `|j - j₀| < k`, `j` has `≥ k / 2` mismatches!
      have hmj : (k : ℝ) / 2 ≤ (mismatchCount (subword A (base + j.1) (by omega)) B : ℝ) := by
        have h0 : mismatchCount (subword A (base + j₀.1) (by omega)) B = 0 :=
          (mismatchCount_eq_zero_iff _ _).mpr hj₀
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        have hval_ne : j.1 ≠ j₀.1 := fun h => hjne (Fin.ext h)
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · rcases lemma_one_case1 A B hwc hcase1 (show base + j.1 < base + j₀.1 by omega)
            (by omega) (by omega) with h | h
          · exact h
          · rw [h0] at h; simp at h; linarith
        · rcases lemma_one_case1 A B hwc hcase1 (show base + j₀.1 < base + j.1 by omega)
            (by omega) (by omega) with h | h
          · rw [h0] at h; simp at h; linarith
          · exact h
      dsimp only [B_sub]; rw [ValueAlg.prob_map]
      have hhi := (thresholdTestVal2_spec (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph)
        (show 0 < m by omega)
        (fun t : Fin m => Sum.inl ⟨base + j.1 + t.1, by omega⟩)
        (fun t : Fin m => Sum.inr t) (fun _ d₁ d₂ => mismatchBool d₁ d₂)
        (β := (k : ℝ) / 4) (by positivity) hk4_le hε0 (by linarith)).2.2 (inputTable A B)
        (by rw [hwt j]; linarith)
      have hc := ValueAlg.prob_compl (thresholdTestVal2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph)
        (show 0 < m by omega)
        (fun t : Fin m => Sum.inl ⟨base + j.1 + t.1, by omega⟩)
        (fun t : Fin m => Sum.inr t) (fun _ d₁ d₂ => mismatchBool d₁ d₂)
        ((k : ℝ) / 4) (by positivity) ε) (inputTable A B) (· = true)
      have hcongr := ValueAlg.prob_congr
        (thresholdTestVal2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph) (show 0 < m by omega)
          (fun t : Fin m => Sum.inl ⟨base + j.1 + t.1, by omega⟩)
          (fun t : Fin m => Sum.inr t) (fun _ d₁ d₂ => mismatchBool d₁ d₂)
          ((k : ℝ) / 4) (by positivity) ε)
        (inputTable A B) (P := fun b : Bool => (!b) = true) (Q := fun b => ¬ b = true)
        (fun b => by cases b <;> simp)
      linarith
    have hfound_j₀ : 1 - δ ≤
        (searchSubroutine len hlen B_sub δ).prob (inputTable A B) (· = some j₀) := by
      have hc := ValueAlg.prob_compl (searchSubroutine len hlen B_sub δ) (inputTable A B) (· =
        some j₀)
      have hmono : (searchSubroutine len hlen B_sub δ).prob (inputTable A B) (fun o => ¬ o =
        some j₀) ≤
          (searchSubroutine len hlen B_sub δ).prob (inputTable A B)
            (fun o => o = none ∨ ∃ j, o = some j ∧ j ≠ j₀) := by
        refine ValueAlg.prob_mono _ _ fun o ho => ?_
        cases o with
        | none => exact Or.inl rfl
        | some j => exact Or.inr ⟨j, rfl, fun h => ho (by rw [h])⟩
      have hu := ValueAlg.prob_or_le (searchSubroutine len hlen B_sub δ) (inputTable A B)
        (· = none) (fun o => ∃ j, o = some j ∧ j ≠ j₀)
      linarith
    unfold caseOneIntervalAlg
    have hbind := ValueAlg.prob_bind_ge (searchSubroutine len hlen B_sub δ)
      (fun o => match o with
        | none => ValueAlg.pure false
        | some j => verifyMatchAtAlg (show 0 < m by omega) (base + j.1) (by omega) (δ / 2))
      (inputTable A B) (· = some j₀) (· = true) (ε₁ := δ) (ε₂ := 0) le_rfl hfound_j₀
      (fun o ho => by
        rw [ho]
        have hv := (verifyMatchAtAlg_spec (show 0 < m by omega) (base + j₀.1) (by omega)
          (δ := δ / 2) (by positivity) (by linarith) A B).1 hj₀
        dsimp only; linarith)
    linarith
  · -- No match in interval: every `j` is rejected by `verifyMatchAtAlg` with prob `≥ 1 - δ / 2`!
    intro hnomatch
    unfold caseOneIntervalAlg
    have hbind := ValueAlg.prob_bind_le (searchSubroutine len hlen B_sub δ)
      (fun o => match o with
        | none => ValueAlg.pure false
        | some j => verifyMatchAtAlg (show 0 < m by omega) (base + j.1) (by omega) (δ / 2))
      (inputTable A B) (fun _ => True) (· = true) (ε₁ := 0) (ε₂ := δ / 2) (by positivity)
      (by rw [ValueAlg.prob_eq_measureProb]; simp [measureProb_univ, ValueAlg.norm_finalState])
      (fun o _ => by
        cases o with
        | none => simp only [ValueAlg.prob_pure, Bool.false_eq_true, ↓reduceIte]; positivity
        | some j =>
          exact (verifyMatchAtAlg_spec (show 0 < m by omega) (base + j.1) (by omega)
            (δ := δ / 2) (by positivity) (by linarith) A B).2 (hnomatch j))
    linarith

/-- **Full Case 1 Algorithm (`caseOneAlg`, `main.tex:222-241`)**: runs `searchSubroutine` over
the `(n - m) / k + 1` intervals covering `[0, n - m]`. -/
noncomputable def caseOneAlg {n m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m) (hmn : m ≤ n) (δ : ℝ) :
    ValueAlg (Fin n ⊕ Fin m) (Option Alph) (alphBits Alph) (alphEnc Alph) Bool :=
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  let numInt := (n - m) / k + 1
  have hnumInt : 0 < numInt := Nat.succ_pos _
  let ε := innerErrBudget numInt δ
  (searchSubroutine numInt hnumInt (fun r : Fin numInt =>
    let base := r.1 * k
    have hbase : base ≤ n - m := by
      have hr : r.1 ≤ (n - m) / k := Nat.le_of_lt_succ r.2
      exact (Nat.mul_le_mul_right k hr).trans (Nat.div_mul_le_self (n - m) k)
    let len := min k (n - m + 1 - base)
    have hlen : 0 < len := by unfold len; omega
    caseOneIntervalAlg hk2 hkm base len hlen (by unfold len; omega) ε) δ).map Option.isSome

theorem queries_caseOneAlg_nat {n m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m) (hmn : m ≤ n) (δ : ℝ) :
    (caseOneAlg (Alph := Alph) hk2 hkm hmn δ).queries ≤
      searchReps δ * (2 * searchAmpBound ((n - m) / k + 1)) *
        (univ.sup fun r : Fin ((n - m) / k + 1) =>
          (caseOneIntervalAlg (Alph := Alph) (n := n) hk2 hkm (r.1 * k)
            (min k (n - m + 1 - r.1 * k)) (by
              have := (Nat.mul_le_mul_right k (Nat.le_of_lt_succ r.2)).trans
                (Nat.div_mul_le_self (n - m) k)
              omega)
            (by
              have := (Nat.mul_le_mul_right k (Nat.le_of_lt_succ r.2)).trans
                (Nat.div_mul_le_self (n - m) k)
              omega) (innerErrBudget ((n - m) / k + 1) δ)).queries) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  unfold caseOneAlg
  rw [ValueAlg.queries_map]
  refine (queries_searchSubroutine ((n - m) / k + 1) (Nat.succ_pos _) _ δ).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem caseOneAlg_spec {n m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m) (hmn : m ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Fin n → Option Alph) (B : Fin m → Option Alph)
    (hwc : totalWildcards A B ≤ k)
    (hcase1 : ∀ d : ℕ, 1 ≤ d → d < k → 3 * k ≤ shiftSum B d) :
    (HasWildcardMatch A B →
      1 - δ ≤ (caseOneAlg (Alph := Alph) hk2 hkm hmn δ).prob (inputTable A B) (· = true)) ∧
    (¬ HasWildcardMatch A B →
      (caseOneAlg (Alph := Alph) hk2 hkm hmn δ).prob (inputTable A B) (· = true) ≤ δ) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  set numInt := (n - m) / k + 1
  have hnumInt : 0 < numInt := Nat.succ_pos _
  set ε := innerErrBudget numInt δ
  have hε0 : 0 < ε := innerErrBudget_pos numInt hδ0
  have hε1 : ε < 1 / 4 := innerErrBudget_lt_quarter numInt hδ1
  let B_int : Fin numInt →
      ValueAlg (Fin n ⊕ Fin m) (Option Alph) (alphBits Alph) (alphEnc Alph) Bool :=
    fun r =>
      let base := r.1 * k
      have hbase : base ≤ n - m :=
        (Nat.mul_le_mul_right k (Nat.le_of_lt_succ r.2)).trans (Nat.div_mul_le_self (n - m) k)
      let len := min k (n - m + 1 - base)
      have hlen : 0 < len := by unfold len; omega
      caseOneIntervalAlg hk2 hkm base len hlen (by unfold len; omega) ε
  obtain ⟨hbad, hcomp⟩ := searchSubroutine_spec hnumInt B_int hδ0 hδ1 (inputTable A B)
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, hmatch⟩
    set r : Fin numInt := ⟨i / k, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩
    set base := r.1 * k
    have hbase : base ≤ n - m :=
      (Nat.mul_le_mul_right k (Nat.le_of_lt_succ r.2)).trans (Nat.div_mul_le_self (n - m) k)
    have hrem_le : i - base < min k (n - m + 1 - base) := by
      have h1 : base ≤ i := Nat.div_mul_le_self i k
      have h2 : i < base + k := by
        have := Nat.lt_div_mul_add (a := i) (b := k) (by omega)
        dsimp only [base, r]; linarith
      omega
    have hgood_r : (1 / 2 : ℝ) ≤ (B_int r).prob (inputTable A B) (· = true) := by
      have hsp := (caseOneIntervalAlg_spec hk2 hkm (base := base)
        (len := min k (n - m + 1 - base)) (by omega) (min_le_left _ _) (by omega)
        hε0 (by linarith) A B hwc hcase1).1
        ⟨⟨i - base, hrem_le⟩, by
          have h1 : base ≤ i := Nat.div_mul_le_self i k
          have heq : base + (i - base) = i := by omega
          convert hmatch using 1⟩
      linarith
    have hnone := hcomp ⟨r, hgood_r⟩
    unfold caseOneAlg
    rw [ValueAlg.prob_map]
    have hc := ValueAlg.prob_compl (searchSubroutine numInt hnumInt B_int δ)
      (inputTable A B) (· = none)
    have hcongr := ValueAlg.prob_congr (searchSubroutine numInt hnumInt B_int δ)
      (inputTable A B) (P := fun o => o.isSome = true) (Q := fun o => ¬ o = none)
      (fun o => by cases o <;> simp)
    linarith
  · intro hnomatch
    unfold caseOneAlg
    rw [ValueAlg.prob_map]
    have hcongr := ValueAlg.prob_congr (searchSubroutine numInt hnumInt B_int δ)
      (inputTable A B) (P := fun o => o.isSome = true)
      (Q := fun o => ∃ r, o = some r ∧ True) (fun o => by cases o <;> simp)
    have hle := hbad (fun _ => True) ε hε0.le fun r _ =>
      (caseOneIntervalAlg_spec hk2 hkm (base := r.1 * k)
        (len := min k (n - m + 1 - r.1 * k)) (by
          have : r.1 * k ≤ n - m :=
            (Nat.mul_le_mul_right k (Nat.le_of_lt_succ r.2)).trans (Nat.div_mul_le_self (n - m) k)
          omega)
        (min_le_left _ _) (by
          have : r.1 * k ≤ n - m :=
            (Nat.mul_le_mul_right k (Nat.le_of_lt_succ r.2)).trans (Nat.div_mul_le_self (n - m) k)
          omega) hε0 (by linarith) A B hwc hcase1).2
        (fun j hm_j => hnomatch ⟨r.1 * k + j.1, by
          have : r.1 * k ≤ n - m :=
            (Nat.mul_le_mul_right k (Nat.le_of_lt_succ r.2)).trans (Nat.div_mul_le_self (n - m) k)
          omega, hm_j⟩)
    linarith [innerErrBudget_mul_le numInt hδ0]

end CaseOneSubroutine

end Papers.arxiv_2507_13885
