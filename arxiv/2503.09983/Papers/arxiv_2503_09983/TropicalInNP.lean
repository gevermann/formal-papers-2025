module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. M. Buchinskiy, M. V. Kotov, A. V.
   Treier, "On tropical knapsack-type problems", arXiv:2503.09983,
   https://arxiv.org/abs/2503.09983, DOI: https://doi.org/10.1142/S021819672650027X. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import Papers.arxiv_2503_09983.Encodings

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_09983.BinaryPolyTime
import Papers.arxiv_2503_09983.BinaryStream

/-!
# Constant-Matrix Embeddings and Karp Reductions for Tropical Matrix Problems

This module formalizes the constant-matrix embedding and polynomial-time many-one
reductions used in Section 3 (Lemmas 6--8 and 10) of Buchinskiy, Kotov, and Treier, *On tropical
knapsack-type problems* (`arXiv:2503.09983`), under standard Lean axioms:

- **Constant-matrix embeddings**: `constMatMaxPlus`, `constMatMaxTimes`,
  `constInstMaxPlus`, `constInstMaxTimes`, semigroup homomorphism laws, and exact membership
  equivalences (`constInstMaxPlus_mem_sspMaxPlus_iff`, `constInstMaxPlus_mem_kpMaxPlus_iff`,
  `constInstMaxTimes_mem_sspMaxTimes_iff`, `constInstMaxTimes_mem_kpMaxTimes_iff`).
- **Polynomial-time many-one reductions**:
  `polyTimeManyOneReducible_natAddSemigroupSSP_sspMaxPlus`,
  `polyTimeManyOneReducible_natAddSemigroupKP_kpMaxPlus`,
  `polyTimeManyOneReducible_pnatMulSemigroupSSP_sspMaxTimes`, and
  `polyTimeManyOneReducible_pnatMulSemigroupKP_kpMaxTimes`.

## Main declarations

- `Papers.arxiv_2503_09983.constMatMaxPlus`, `Papers.arxiv_2503_09983.constMatMaxTimes`,
  `Papers.arxiv_2503_09983.constInstMaxPlus`, `Papers.arxiv_2503_09983.constInstMaxTimes`.
- `Papers.arxiv_2503_09983.mulMaxPlus_constMatMaxPlus`,
  `Papers.arxiv_2503_09983.powMaxPlus_constMatMaxPlus`,
  `Papers.arxiv_2503_09983.mulMaxTimes_constMatMaxTimes`,
  `Papers.arxiv_2503_09983.powMaxTimes_constMatMaxTimes`.
- `Papers.arxiv_2503_09983.constInstMaxPlus_mem_sspMaxPlus_iff`,
  `Papers.arxiv_2503_09983.constInstMaxPlus_mem_kpMaxPlus_iff`,
  `Papers.arxiv_2503_09983.constInstMaxTimes_mem_sspMaxTimes_iff`,
  `Papers.arxiv_2503_09983.constInstMaxTimes_mem_kpMaxTimes_iff`.
- `Papers.arxiv_2503_09983.polyTimeManyOneReducible_natAddSemigroupSSP_sspMaxPlus`,
  `Papers.arxiv_2503_09983.polyTimeManyOneReducible_natAddSemigroupKP_kpMaxPlus`,
  `Papers.arxiv_2503_09983.polyTimeManyOneReducible_pnatMulSemigroupSSP_sspMaxTimes`,
  `Papers.arxiv_2503_09983.polyTimeManyOneReducible_pnatMulSemigroupKP_kpMaxTimes`.

## Source correspondence

- Section 3, constant-matrix embedding (`\label{FDef}`, lines 431--544 and 605--612).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_09983

open Computability

/-! ### Micro-DSL for `ComputableInPolyTime` and `joinSep` Equation Helpers -/

section DSL

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pbinAdd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binAdd

private lemma pbinMul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binMul

private lemma pbinMax {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ max (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binMax

private lemma pbinLe {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binLe

private lemma pbinEq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binEq

private lemma reencodeOutBin {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (h : ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeBinaryNat (f x))) :
    ComputableInPolyTime ea encodeBinaryNat f := by
  rcases computableInPolyTime_iff.mp h with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun x ↦ M.outputsFun x }⟩

private lemma hBinRaw :
    ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool) encodeBinaryNat :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma precompEnc {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : List αΓ × List Bool → β}
    (hf : ComputableInPolyTime
      (encodeProdList (id : List αΓ → List αΓ) (id : List Bool → List Bool)) eb f) :
    ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) eb
      (fun p ↦ f (ea p.1, p.2)) := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun p ↦ ?_ }⟩
  have hout := M.outputsFun (ea p.1, p.2)
  simpa [encodeProdList_def] using hout

end DSL

private lemma joinSep_nil' {α : Type*} (sep : α) : joinSep sep [] = [] := rfl

private lemma joinSep_singleton' {α : Type*} (sep : α) (b : List α) : joinSep sep [b] = b := rfl

private lemma joinSep_cons_cons' {α : Type*} (sep : α) (b b' : List α) (bs : List (List α)) :
    joinSep sep (b :: b' :: bs) = b ++ sep :: joinSep sep (b' :: bs) := rfl

private lemma getD_flatMap_uniform {α β : Type*} (l : List α) (g : α → List β) (W : ℕ)
    (hlen : ∀ x ∈ l, (g x).length = W) (i : ℕ) (hi : i < l.length) (t : ℕ) (ht : t < W)
    (d : β) :
    (l.flatMap g).getD (i * W + t) d = (g (l[i]'hi)).getD t d := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx : (g x).length = W := hlen x List.mem_cons_self
    have hxs : ∀ y ∈ xs, (g y).length = W := fun y hy ↦ hlen y (List.mem_cons_of_mem _ hy)
    cases i with
    | zero =>
      rw [List.flatMap_cons, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega), List.getD_eq_getElem?_getD]
      simp
    | succ i' =>
      rw [List.flatMap_cons, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hx, Nat.succ_mul]; omega), hx,
        show (i' + 1) * W + t - W = i' * W + t by rw [Nat.succ_mul]; omega]
      simpa [List.getD_eq_getElem?_getD] using ih hxs i' (by simpa using hi)

/-! ### Constant-Matrix Embedding and Karp Reductions -/

/-- Constant $k \times k$ max-plus matrix with every entry equal to `a : ℕ`. -/
def constMatMaxPlus (k : ℕ) (a : ℕ) : MaxPlusMat k :=
  fun _ _ ↦ a

lemma constMatMaxPlus_def (k : ℕ) (a : ℕ) : constMatMaxPlus k a = fun _ _ ↦ a := rfl

@[simp, grind =]
lemma constMatMaxPlus_apply (k : ℕ) (a : ℕ) (i j : Fin k) : constMatMaxPlus k a i j = a := rfl

/-- Constant $k \times k$ max-times matrix with every entry equal to `a : ℕ+`. -/
def constMatMaxTimes (k : ℕ) (a : ℕ+) : MaxTimesMat k :=
  fun _ _ ↦ a

lemma constMatMaxTimes_def (k : ℕ) (a : ℕ+) : constMatMaxTimes k a = fun _ _ ↦ a := rfl

@[simp, grind =]
lemma constMatMaxTimes_apply (k : ℕ) (a : ℕ+) (i j : Fin k) : constMatMaxTimes k a i j = a := rfl

/-- Constant-matrix embedding of a natural-number instance `I : TropInst ℕ` into
`TropInst (MaxPlusMat k)`. -/
def constInstMaxPlus (k : ℕ) (I : TropInst ℕ) : TropInst (MaxPlusMat k) :=
  ⟨I.weights.map (constMatMaxPlus k), constMatMaxPlus k I.target⟩

lemma constInstMaxPlus_def (k : ℕ) (I : TropInst ℕ) :
    constInstMaxPlus k I = ⟨I.weights.map (constMatMaxPlus k), constMatMaxPlus k I.target⟩ := rfl

@[simp, grind =]
lemma constInstMaxPlus_weights (k : ℕ) (I : TropInst ℕ) :
    (constInstMaxPlus k I).weights = I.weights.map (constMatMaxPlus k) := rfl

@[simp, grind =]
lemma constInstMaxPlus_target (k : ℕ) (I : TropInst ℕ) :
    (constInstMaxPlus k I).target = constMatMaxPlus k I.target := rfl

/-- Constant-matrix embedding of a positive-integer instance `I : TropInst ℕ+` into
`TropInst (MaxTimesMat k)`. -/
def constInstMaxTimes (k : ℕ) (I : TropInst ℕ+) : TropInst (MaxTimesMat k) :=
  ⟨I.weights.map (constMatMaxTimes k), constMatMaxTimes k I.target⟩

lemma constInstMaxTimes_def (k : ℕ) (I : TropInst ℕ+) :
    constInstMaxTimes k I = ⟨I.weights.map (constMatMaxTimes k), constMatMaxTimes k I.target⟩ :=
  rfl

@[simp, grind =]
lemma constInstMaxTimes_weights (k : ℕ) (I : TropInst ℕ+) :
    (constInstMaxTimes k I).weights = I.weights.map (constMatMaxTimes k) := rfl

@[simp, grind =]
lemma constInstMaxTimes_target (k : ℕ) (I : TropInst ℕ+) :
    (constInstMaxTimes k I).target = constMatMaxTimes k I.target := rfl

private lemma constMatMaxPlus_injective (k : ℕ) [NeZero k] :
    Function.Injective (constMatMaxPlus k) := by
  intro a b h
  have h0 := congrFun (congrFun h ⟨0, NeZero.pos k⟩) ⟨0, NeZero.pos k⟩
  simpa using h0

private lemma constMatMaxTimes_injective (k : ℕ) [NeZero k] :
    Function.Injective (constMatMaxTimes k) := by
  intro a b h
  have h0 := congrFun (congrFun h ⟨0, NeZero.pos k⟩) ⟨0, NeZero.pos k⟩
  simpa using h0

/-- Multiplication law $f(a) \otimes f(b) = f(a + b)$ for constant max-plus matrices. -/
theorem mulMaxPlus_constMatMaxPlus (k : ℕ) [NeZero k] (a b : ℕ) :
    mulMaxPlus (constMatMaxPlus k a) (constMatMaxPlus k b) = constMatMaxPlus k (a + b) := by
  ext i j
  rw [mulMaxPlus_apply, constMatMaxPlus_apply]
  exact Finset.sup'_eq_of_forall Finset.univ_nonempty _ fun _ _ ↦ rfl

/-- Positive power law $f(a)^{\otimes x} = f(x \cdot a)$ (`1 ≤ x`) for constant max-plus
matrices. -/
theorem powMaxPlus_constMatMaxPlus (k : ℕ) [NeZero k] (a : ℕ) {x : ℕ} (hx : 1 ≤ x) :
    powMaxPlus (constMatMaxPlus k a) x = constMatMaxPlus k (x * a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hx
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show d + 1 + 1 = (d + 1) + 1 by omega, powMaxPlus_succ _ (by omega),
      ih (by omega), mulMaxPlus_constMatMaxPlus]
    congr 1; ring

/-- Multiplication law $f(a) \otimes f(b) = f(a \cdot b)$ for constant max-times matrices. -/
theorem mulMaxTimes_constMatMaxTimes (k : ℕ) [NeZero k] (a b : ℕ+) :
    mulMaxTimes (constMatMaxTimes k a) (constMatMaxTimes k b) = constMatMaxTimes k (a * b) := by
  ext i j
  rw [mulMaxTimes_apply, constMatMaxTimes_apply]
  exact Finset.sup'_eq_of_forall Finset.univ_nonempty _ fun _ _ ↦ rfl

/-- Positive power law $f(a)^{\otimes x} = f(a^x)$ (`1 ≤ x`) for constant max-times
matrices. -/
theorem powMaxTimes_constMatMaxTimes (k : ℕ) [NeZero k] (a : ℕ+) {x : ℕ} (hx : 1 ≤ x) :
    powMaxTimes (constMatMaxTimes k a) x = constMatMaxTimes k (a ^ x) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hx
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show d + 1 + 1 = (d + 1) + 1 by omega, powMaxTimes_succ _ (by omega),
      ih (by omega), mulMaxTimes_constMatMaxTimes, ← pow_succ]

/-- Exact membership equivalence for `constInstMaxPlus k I ∈ sspMaxPlus k`. -/
theorem constInstMaxPlus_mem_sspMaxPlus_iff (k : ℕ) [NeZero k] (I : TropInst ℕ) :
    constInstMaxPlus k I ∈ sspMaxPlus k ↔ I ∈ natAddSemigroupSSP := by
  simp only [mem_sspMaxPlus_iff, mem_natAddSemigroupSSP_iff, constInstMaxPlus_weights,
    constInstMaxPlus_target, List.length_map]
  constructor
  · rintro ⟨exps, hlen, h01, hev⟩
    refine ⟨exps, hlen, h01, ?_⟩
    rw [← evalSubprod_map (· + ·) (fun w x ↦ x * w) mulMaxPlus powMaxPlus (constMatMaxPlus k)
      (fun a b ↦ (mulMaxPlus_constMatMaxPlus k a b).symm)
      (fun a _ hx ↦ (powMaxPlus_constMatMaxPlus k a hx).symm)
      I.weights exps] at hev
    cases hsub : evalSubprod (· + ·) (fun w x ↦ x * w) I.weights exps with
    | none => rw [hsub, Option.map_none] at hev; cases hev
    | some v =>
      rw [hsub, Option.map_some, Option.some.injEq] at hev
      exact congrArg some (constMatMaxPlus_injective k hev)
  · rintro ⟨exps, hlen, h01, hev⟩
    refine ⟨exps, hlen, h01, ?_⟩
    rw [← evalSubprod_map (· + ·) (fun w x ↦ x * w) mulMaxPlus powMaxPlus (constMatMaxPlus k)
      (fun a b ↦ (mulMaxPlus_constMatMaxPlus k a b).symm)
      (fun a _ hx ↦ (powMaxPlus_constMatMaxPlus k a hx).symm)
      I.weights exps, hev, Option.map_some]

/-- Exact membership equivalence for `constInstMaxPlus k I ∈ kpMaxPlus k`. -/
theorem constInstMaxPlus_mem_kpMaxPlus_iff (k : ℕ) [NeZero k] (I : TropInst ℕ) :
    constInstMaxPlus k I ∈ kpMaxPlus k ↔ I ∈ natAddSemigroupKP := by
  simp only [mem_kpMaxPlus_iff, mem_natAddSemigroupKP_iff, constInstMaxPlus_weights,
    constInstMaxPlus_target, List.length_map]
  constructor
  · rintro ⟨exps, hlen, hev⟩
    refine ⟨exps, hlen, ?_⟩
    rw [← evalSubprod_map (· + ·) (fun w x ↦ x * w) mulMaxPlus powMaxPlus (constMatMaxPlus k)
      (fun a b ↦ (mulMaxPlus_constMatMaxPlus k a b).symm)
      (fun a _ hx ↦ (powMaxPlus_constMatMaxPlus k a hx).symm)
      I.weights exps] at hev
    cases hsub : evalSubprod (· + ·) (fun w x ↦ x * w) I.weights exps with
    | none => rw [hsub, Option.map_none] at hev; cases hev
    | some v =>
      rw [hsub, Option.map_some, Option.some.injEq] at hev
      exact congrArg some (constMatMaxPlus_injective k hev)
  · rintro ⟨exps, hlen, hev⟩
    refine ⟨exps, hlen, ?_⟩
    rw [← evalSubprod_map (· + ·) (fun w x ↦ x * w) mulMaxPlus powMaxPlus (constMatMaxPlus k)
      (fun a b ↦ (mulMaxPlus_constMatMaxPlus k a b).symm)
      (fun a _ hx ↦ (powMaxPlus_constMatMaxPlus k a hx).symm)
      I.weights exps, hev, Option.map_some]

/-- Exact membership equivalence for `constInstMaxTimes k I ∈ sspMaxTimes k`. -/
theorem constInstMaxTimes_mem_sspMaxTimes_iff (k : ℕ) [NeZero k] (I : TropInst ℕ+) :
    constInstMaxTimes k I ∈ sspMaxTimes k ↔ I ∈ pnatMulSemigroupSSP := by
  simp only [mem_sspMaxTimes_iff, mem_pnatMulSemigroupSSP_iff, constInstMaxTimes_weights,
    constInstMaxTimes_target, List.length_map]
  constructor
  · rintro ⟨exps, hlen, h01, hev⟩
    refine ⟨exps, hlen, h01, ?_⟩
    rw [← evalSubprod_map (· * ·) (fun w x ↦ w ^ x) mulMaxTimes powMaxTimes (constMatMaxTimes k)
      (fun a b ↦ (mulMaxTimes_constMatMaxTimes k a b).symm)
      (fun a _ hx ↦ (powMaxTimes_constMatMaxTimes k a hx).symm)
      I.weights exps] at hev
    cases hsub : evalSubprod (· * ·) (fun w x ↦ w ^ x) I.weights exps with
    | none => rw [hsub, Option.map_none] at hev; cases hev
    | some v =>
      rw [hsub, Option.map_some, Option.some.injEq] at hev
      exact congrArg some (constMatMaxTimes_injective k hev)
  · rintro ⟨exps, hlen, h01, hev⟩
    refine ⟨exps, hlen, h01, ?_⟩
    rw [← evalSubprod_map (· * ·) (fun w x ↦ w ^ x) mulMaxTimes powMaxTimes (constMatMaxTimes k)
      (fun a b ↦ (mulMaxTimes_constMatMaxTimes k a b).symm)
      (fun a _ hx ↦ (powMaxTimes_constMatMaxTimes k a hx).symm)
      I.weights exps, hev, Option.map_some]

/-- Exact membership equivalence for `constInstMaxTimes k I ∈ kpMaxTimes k`. -/
theorem constInstMaxTimes_mem_kpMaxTimes_iff (k : ℕ) [NeZero k] (I : TropInst ℕ+) :
    constInstMaxTimes k I ∈ kpMaxTimes k ↔ I ∈ pnatMulSemigroupKP := by
  simp only [mem_kpMaxTimes_iff, mem_pnatMulSemigroupKP_iff, constInstMaxTimes_weights,
    constInstMaxTimes_target, List.length_map]
  constructor
  · rintro ⟨exps, hlen, hev⟩
    refine ⟨exps, hlen, ?_⟩
    rw [← evalSubprod_map (· * ·) (fun w x ↦ w ^ x) mulMaxTimes powMaxTimes (constMatMaxTimes k)
      (fun a b ↦ (mulMaxTimes_constMatMaxTimes k a b).symm)
      (fun a _ hx ↦ (powMaxTimes_constMatMaxTimes k a hx).symm)
      I.weights exps] at hev
    cases hsub : evalSubprod (· * ·) (fun w x ↦ w ^ x) I.weights exps with
    | none => rw [hsub, Option.map_none] at hev; cases hev
    | some v =>
      rw [hsub, Option.map_some, Option.some.injEq] at hev
      exact congrArg some (constMatMaxTimes_injective k hev)
  · rintro ⟨exps, hlen, hev⟩
    refine ⟨exps, hlen, ?_⟩
    rw [← evalSubprod_map (· * ·) (fun w x ↦ w ^ x) mulMaxTimes powMaxTimes (constMatMaxTimes k)
      (fun a b ↦ (mulMaxTimes_constMatMaxTimes k a b).symm)
      (fun a _ hx ↦ (powMaxTimes_constMatMaxTimes k a hx).symm)
      I.weights exps, hev, Option.map_some]

/-! #### Polynomial-Time Computation of `constInstMaxPlus` and `constInstMaxTimes` -/

private def symBit1 : TropBinSym → Bool
  | .bit0 | .bit1 => false
  | .entrySep | .matSep => true

private def symBit2 : TropBinSym → Bool
  | .bit0 | .entrySep => false
  | .bit1 | .matSep => true

private def symToBoolPair (s : TropBinSym) : List Bool :=
  [symBit1 s, symBit2 s]

private def symToSum (s : TropBinSym) : Bool ⊕ Bool :=
  if symBit1 s then .inl (symBit2 s) else .inr (symBit2 s)

private def sumToTropSym : Bool ⊕ Bool → TropBinSym
  | .inl false => .entrySep
  | .inl true => .matSep
  | .inr false => .bit0
  | .inr true => .bit1

private lemma sumToTropSym_symToSum (s : TropBinSym) : sumToTropSym (symToSum s) = s := by
  cases s <;> rfl

private lemma pairDecode_flatMap_symToBoolPair (u : List TropBinSym) (rest : List Bool) :
    pairDecode (u.flatMap symToBoolPair ++ rest) = u.map symToSum ++ pairDecode rest := by
  induction u with
  | nil => simp
  | cons s u ih =>
    simp only [List.flatMap_cons, symToBoolPair, List.cons_append,
      List.nil_append, pairDecode_cons_cons, List.map_cons, ih]
    rfl

private def toSymPair (L : List TropBinSym) : List Bool × List Bool :=
  (L.map symBit1, L.map symBit2)

private lemma computableInPolyTime_toSymPair :
    ComputableInPolyTime (id : List TropBinSym → List TropBinSym)
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)) toSymPair :=
  (computableInPolyTime_map symBit1).prodMk (computableInPolyTime_map symBit2)

private lemma symPair_bit1_getD (L : List TropBinSym) (q : ℕ) :
    (L.map symBit1).getD q false = symBit1 (L.getD q .bit0) := by
  by_cases hq : q < L.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq,
      Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq,
      Option.getD_some]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    rfl

private lemma symPair_bit2_getD (L : List TropBinSym) (q : ℕ) :
    (L.map symBit2).getD q false = symBit2 (L.getD q .bit0) := by
  by_cases hq : q < L.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq,
      Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq,
      Option.getD_some]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    rfl

private lemma isMatSep_eq_symPair (L : List TropBinSym) (q : ℕ) :
    ((L.map symBit1).getD q false && (L.map symBit2).getD q false) =
      decide (L.getD q .bit0 = .matSep) := by
  rw [symPair_bit1_getD, symPair_bit2_getD]
  cases L.getD q .bit0 <;> rfl

private lemma isEntrySep_eq_symPair (L : List TropBinSym) (q : ℕ) :
    ((L.map symBit1).getD q false && !((L.map symBit2).getD q false)) =
      decide (L.getD q .bit0 = .entrySep) := by
  rw [symPair_bit1_getD, symPair_bit2_getD]
  cases L.getD q .bit0 <;> rfl

private lemma isBit1_eq_symPair (L : List TropBinSym) (q : ℕ) :
    (!((L.map symBit1).getD q false) && (L.map symBit2).getD q false) =
      decide (L.getD q .bit0 = .bit1) := by
  rw [symPair_bit1_getD, symPair_bit2_getD]
  cases L.getD q .bit0 <;> rfl

private def expandBlockStart (L : List TropBinSym) (i : ℕ) : ℕ :=
  ((List.range i).filter fun s ↦
    (List.range i).any fun p ↦ decide (s ≤ p) && decide (L.getD p .bit0 = .matSep)).length

private def expandBlocksRaw (k : ℕ) (L : List TropBinSym) : List Bool :=
  (List.range (L.length + 1)).flatMap fun i ↦
    if i < L.length ∧ L.getD i .bit0 ≠ .matSep then []
    else
      let st := expandBlockStart L i
      ((List.range (k ^ 2)).flatMap fun r ↦
        ((List.range (i - st)).flatMap fun t ↦
          [symBit1 (L.getD (st + t) .bit0), symBit2 (L.getD (st + t) .bit0)]) ++
          (if r + 1 < k ^ 2 then [true, false] else [])) ++
        (if i < L.length then [true, true] else [])

private def expandBlocksSym (k : ℕ) (L : List TropBinSym) : List TropBinSym :=
  (pairDecode (expandBlocksRaw k L)).map sumToTropSym

private lemma list_range_add' (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma list_range_succ_cons (n : ℕ) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  have := list_range_add' 1 n
  rw [show 1 + n = n + 1 by omega, List.range_one] at this
  simpa [Nat.add_comm] using this

private lemma expandBlockStart_nil_or_no_matSep {L : List TropBinSym} {i : ℕ}
    (hno : ∀ p < i, L.getD p .bit0 ≠ .matSep) :
    expandBlockStart L i = 0 := by
  rw [expandBlockStart, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro s _
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    not_exists, not_and]
  intro p hp _
  exact hno p hp

private lemma expandBlockStart_append_matSep (b L' : List TropBinSym) (j : ℕ) :
    expandBlockStart (b ++ .matSep :: L') (b.length + 1 + j) =
      b.length + 1 + expandBlockStart L' j := by
  have hget_at : (b ++ .matSep :: L').getD b.length .bit0 = .matSep := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have hget_shift : ∀ p : ℕ,
      (b ++ .matSep :: L').getD (b.length + 1 + p) .bit0 = L'.getD p .bit0 := fun p ↦ by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega),
      show b.length + 1 + p - b.length = p + 1 by omega]
    rfl
  have hpre : ((List.range (b.length + 1)).filter fun s ↦
      (List.range (b.length + 1 + j)).any fun p ↦
        decide (s ≤ p) && decide ((b ++ .matSep :: L').getD p .bit0 = .matSep)).length =
      b.length + 1 := by
    rw [List.filter_eq_self.mpr ?_, List.length_range]
    intro s hs
    have hsl := List.mem_range.mp hs
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨b.length, by omega, by omega, hget_at⟩
  have hpost : (((List.range j).map (b.length + 1 + ·)).filter fun s ↦
      (List.range (b.length + 1 + j)).any fun p ↦
        decide (s ≤ p) && decide ((b ++ .matSep :: L').getD p .bit0 = .matSep)).length =
      expandBlockStart L' j := by
    rw [expandBlockStart, List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun s _ ↦ ?_
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨p, hp, hsp, hmat⟩
      have hp_ge : b.length + 1 ≤ p := by omega
      obtain ⟨q, rfl⟩ : ∃ q, p = b.length + 1 + q := ⟨p - (b.length + 1), by omega⟩
      rw [hget_shift q] at hmat
      exact ⟨q, by omega, by omega, hmat⟩
    · rintro ⟨q, hqj, hsq, hmat⟩
      refine ⟨b.length + 1 + q, by omega, by omega, ?_⟩
      rwa [hget_shift q]
  rw [expandBlockStart, list_range_add' (b.length + 1) j, List.filter_append, List.length_append,
    ← list_range_add' (b.length + 1) j, hpre, hpost]

private lemma slice_symToBoolPair_eq_flatMap (b : List TropBinSym) :
    ((List.range b.length).flatMap fun t ↦
      [symBit1 (b.getD t .bit0), symBit2 (b.getD t .bit0)]) = b.flatMap symToBoolPair := by
  induction b with
  | nil => simp
  | cons s bs ih =>
    rw [List.length_cons, list_range_succ_cons, List.flatMap_cons, List.flatMap_map,
      List.flatMap_cons]
    congr 1

private lemma rep_block_flatMap_eq (b : List TropBinSym) (m : ℕ) :
    ((List.range m).flatMap fun r ↦
      b.flatMap symToBoolPair ++ if r + 1 < m then [true, false] else []) =
    (joinSep .entrySep (List.replicate m b)).flatMap symToBoolPair := by
  induction m with
  | zero => simp [joinSep_nil']
  | succ m ih =>
    cases m with
    | zero => simp [joinSep_singleton']
    | succ m' =>
      rw [list_range_succ_cons, List.flatMap_cons, List.flatMap_map,
        ite_eq_left (by omega : 0 + 1 < m' + 2)]
      have hshift : (List.range (m' + 1)).flatMap
          (fun r ↦ b.flatMap symToBoolPair ++
            if r + 1 + 1 < m' + 2 then [true, false] else []) =
          (List.range (m' + 1)).flatMap
            (fun r ↦ b.flatMap symToBoolPair ++
              if r + 1 < m' + 1 then [true, false] else []) :=
        List.flatMap_congr fun r _ ↦ by
          by_cases hr : r + 1 < m' + 1 <;>
            simp [hr, show r + 1 + 1 < m' + 2 ↔ r + 1 < m' + 1 by omega]
      rw [hshift, ih, show m' + 1 + 1 = (m' + 1) + 1 by rfl,
        List.replicate_succ (n := m' + 1), List.replicate_succ (n := m'), joinSep_cons_cons',
        List.flatMap_append, List.flatMap_cons, List.append_assoc]
      rfl

private lemma expandBlocksRaw_joinSep (k : ℕ) :
    ∀ bs : List (List TropBinSym), bs ≠ [] → (∀ b ∈ bs, TropBinSym.matSep ∉ b) →
      expandBlocksRaw k (joinSep .matSep bs) =
        (joinSep .matSep (bs.map fun b ↦ joinSep .entrySep (List.replicate (k ^ 2) b))).flatMap
          symToBoolPair
  | [], h, _ => absurd rfl h
  | [b], _, hn => by
    rw [joinSep_singleton', List.map_singleton, joinSep_singleton']
    have hno : ∀ p < b.length, b.getD p .bit0 ≠ .matSep := fun p hp hmat ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some] at hmat
      exact hn b List.mem_cons_self (hmat ▸ List.getElem_mem hp)
    rw [expandBlocksRaw, List.range_succ, List.flatMap_append]
    have hpre_nil : ((List.range b.length).flatMap fun i ↦
        if i < b.length ∧ b.getD i .bit0 ≠ .matSep then []
        else
          let st := expandBlockStart b i
          ((List.range (k ^ 2)).flatMap fun r ↦
            ((List.range (i - st)).flatMap fun t ↦
              [symBit1 (b.getD (st + t) .bit0), symBit2 (b.getD (st + t) .bit0)]) ++
              (if r + 1 < k ^ 2 then [true, false] else [])) ++
            (if i < b.length then [true, true] else [])) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro i hi
      have hlt := List.mem_range.mp hi
      rw [ite_eq_left ⟨hlt, hno i hlt⟩]
    rw [hpre_nil, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [ite_eq_right (by simp), ite_eq_right (by simp),
      show expandBlockStart b b.length = 0 from expandBlockStart_nil_or_no_matSep hno]
    simp only [Nat.sub_zero, Nat.zero_add, slice_symToBoolPair_eq_flatMap, List.append_nil]
    exact rep_block_flatMap_eq b (k ^ 2)
  | b :: b' :: bs, _, hn => by
    have hb_no : TropBinSym.matSep ∉ b := hn b List.mem_cons_self
    have hrest_no : ∀ c ∈ b' :: bs, TropBinSym.matSep ∉ c :=
      fun c hc ↦ hn c (List.mem_cons_of_mem _ hc)
    have ih := expandBlocksRaw_joinSep k (b' :: bs) (List.cons_ne_nil _ _) hrest_no
    let L' := joinSep .matSep (b' :: bs)
    rw [joinSep_cons_cons', List.map_cons, List.map_cons, joinSep_cons_cons',
      List.flatMap_append, List.flatMap_cons]
    change expandBlocksRaw k (b ++ .matSep :: L') = _
    have hno : ∀ p < b.length, (b ++ .matSep :: L').getD p .bit0 ≠ .matSep := fun p hp hmat ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hp, List.getElem?_eq_getElem hp,
        Option.getD_some] at hmat
      exact hb_no (hmat ▸ List.getElem_mem hp)
    have hrange : List.range ((b ++ .matSep :: L').length + 1) =
        (List.range b.length ++ [b.length]) ++
          (List.range (L'.length + 1)).map (b.length + 1 + ·) := by
      have hlen : (b ++ .matSep :: L').length + 1 = (b.length + 1) + (L'.length + 1) := by
        simp; omega
      rw [hlen, list_range_add' (b.length + 1) (L'.length + 1), List.range_succ]
    rw [expandBlocksRaw, hrange, List.flatMap_append, List.flatMap_append]
    have hpre_nil : ((List.range b.length).flatMap fun i ↦
        if i < (b ++ .matSep :: L').length ∧ (b ++ .matSep :: L').getD i .bit0 ≠ .matSep then []
        else
          let st := expandBlockStart (b ++ .matSep :: L') i
          ((List.range (k ^ 2)).flatMap fun r ↦
            ((List.range (i - st)).flatMap fun t ↦
              [symBit1 ((b ++ .matSep :: L').getD (st + t) .bit0),
                symBit2 ((b ++ .matSep :: L').getD (st + t) .bit0)]) ++
              (if r + 1 < k ^ 2 then [true, false] else [])) ++
            (if i < (b ++ .matSep :: L').length then [true, true] else [])) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro i hi
      have hlt := List.mem_range.mp hi
      have hlt2 : i < (b ++ .matSep :: L').length := by simp; omega
      rw [ite_eq_left ⟨hlt2, hno i hlt⟩]
    have hmid : ([b.length].flatMap fun i ↦
        if i < (b ++ .matSep :: L').length ∧ (b ++ .matSep :: L').getD i .bit0 ≠ .matSep then []
        else
          let st := expandBlockStart (b ++ .matSep :: L') i
          ((List.range (k ^ 2)).flatMap fun r ↦
            ((List.range (i - st)).flatMap fun t ↦
              [symBit1 ((b ++ .matSep :: L').getD (st + t) .bit0),
                symBit2 ((b ++ .matSep :: L').getD (st + t) .bit0)]) ++
              (if r + 1 < k ^ 2 then [true, false] else [])) ++
            (if i < (b ++ .matSep :: L').length then [true, true] else [])) =
        (joinSep .entrySep (List.replicate (k ^ 2) b)).flatMap symToBoolPair ++ [true, true] := by
      have hget_at : (b ++ .matSep :: L').getD b.length .bit0 = .matSep := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      have hlt_at : b.length < (b ++ .matSep :: L').length := by simp
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [ite_eq_right (by intro h; exact h.2 hget_at), ite_eq_left hlt_at,
        show expandBlockStart (b ++ .matSep :: L') b.length = 0 from
          expandBlockStart_nil_or_no_matSep hno, Nat.sub_zero]
      simp only [Nat.zero_add]
      have hslice : ((List.range b.length).flatMap fun t ↦
          [symBit1 ((b ++ .matSep :: L').getD t .bit0),
            symBit2 ((b ++ .matSep :: L').getD t .bit0)]) = b.flatMap symToBoolPair := by
        rw [← slice_symToBoolPair_eq_flatMap b]
        refine List.flatMap_congr fun t ht ↦ ?_
        have htlt := List.mem_range.mp ht
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left htlt,
          ← List.getD_eq_getElem?_getD]
      rw [hslice]
      congr 1
      exact rep_block_flatMap_eq b (k ^ 2)
    have hpost : (((List.range (L'.length + 1)).map (b.length + 1 + ·)).flatMap fun i ↦
        if i < (b ++ .matSep :: L').length ∧ (b ++ .matSep :: L').getD i .bit0 ≠ .matSep then []
        else
          let st := expandBlockStart (b ++ .matSep :: L') i
          ((List.range (k ^ 2)).flatMap fun r ↦
            ((List.range (i - st)).flatMap fun t ↦
              [symBit1 ((b ++ .matSep :: L').getD (st + t) .bit0),
                symBit2 ((b ++ .matSep :: L').getD (st + t) .bit0)]) ++
              (if r + 1 < k ^ 2 then [true, false] else [])) ++
            (if i < (b ++ .matSep :: L').length then [true, true] else [])) =
        expandBlocksRaw k L' := by
      rw [expandBlocksRaw, List.flatMap_map]
      refine List.flatMap_congr fun j _ ↦ ?_
      have hlen_lt : b.length + 1 + j < (b ++ .matSep :: L').length ↔ j < L'.length := by
        simp; omega
      have hget_shift : ∀ p : ℕ,
          (b ++ .matSep :: L').getD (b.length + 1 + p) .bit0 = L'.getD p .bit0 := fun p ↦ by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega),
          show b.length + 1 + p - b.length = p + 1 by omega]
        rfl
      simp only [hlen_lt, hget_shift j, expandBlockStart_append_matSep,
        show b.length + 1 + j - (b.length + 1 + expandBlockStart L' j) =
          j - expandBlockStart L' j by omega]
      by_cases hcond : j < L'.length ∧ L'.getD j .bit0 ≠ .matSep
      · rw [ite_eq_left hcond, ite_eq_left hcond]
      · rw [ite_eq_right hcond, ite_eq_right hcond]
        congr 2
        funext r
        congr 1
        refine List.flatMap_congr fun t _ ↦ ?_
        rw [show b.length + 1 + expandBlockStart L' j + t =
          b.length + 1 + (expandBlockStart L' j + t) by omega, hget_shift]
    rw [hpre_nil, List.nil_append, hmid, hpost, ih]
    simp only [List.append_assoc]
    rfl

private lemma expandBlocksSym_joinSep (k : ℕ) (bs : List (List TropBinSym))
    (hne : bs ≠ []) (hn : ∀ b ∈ bs, TropBinSym.matSep ∉ b) :
    expandBlocksSym k (joinSep .matSep bs) =
      joinSep .matSep (bs.map fun b ↦ joinSep .entrySep (List.replicate (k ^ 2) b)) := by
  rw [expandBlocksSym, expandBlocksRaw_joinSep k bs hne hn]
  have hpd := pairDecode_flatMap_symToBoolPair
    (joinSep .matSep (bs.map fun b ↦ joinSep .entrySep (List.replicate (k ^ 2) b))) []
  rw [List.append_nil, pairDecode_nil, List.append_nil] at hpd
  rw [hpd, List.map_map]
  have hid : (sumToTropSym ∘ symToSum) = id := funext sumToTropSym_symToSum
  rw [hid, List.map_id]

private lemma computableInPolyTime_expandBlocksSym (k : ℕ) :
    ComputableInPolyTime (id : List TropBinSym → List TropBinSym)
      (id : List TropBinSym → List TropBinSym) (expandBlocksSym k) := by
  let encL := (id : List TropBinSym → List TropBinSym)
  let encSP := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let encSPI := encodeProdList encSP unaryUnit
  let encSPI2 := encodeProdList encSPI unaryUnit
  let encSPIR := encodeProdList encSPI unaryUnit
  let sp1 : ComputableInPolyTime encSP (id : List Bool → List Bool) Prod.fst := pfst
  let sp2 : ComputableInPolyTime encSP (id : List Bool → List Bool) Prod.snd := psnd
  have hsp : ComputableInPolyTime encL encSP toSymPair := computableInPolyTime_toSymPair
  have hlenSP : ComputableInPolyTime encSP unaryUnit
      (fun sp : List Bool × List Bool ↦ sp.1.length) :=
    sp1.comp (computableInPolyTime_length id)
  have hmatAt : ComputableInPolyTime encSPI encodeBool
      (fun q : (List Bool × List Bool) × ℕ ↦ q.1.1.getD q.2 false && q.1.2.getD q.2 false) :=
    (pgetD (pfst.comp sp1) psnd).and (pgetD (pfst.comp sp2) psnd)
  have hhasMat : ComputableInPolyTime encSPI2 encodeBool
      (fun q : ((List Bool × List Bool) × ℕ) × ℕ ↦
        (List.range q.1.2).any fun p ↦
          decide (q.2 ≤ p) && (q.1.1.1.getD p false && q.1.1.2.getD p false)) := by
    let hB : ComputableInPolyTime encSPI2 unaryUnit
        (fun q : ((List Bool × List Bool) × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
    let hP : ComputableInPolyTime (encodeProdList encSPI2 unaryUnit) encodeBool
        (fun w : (((List Bool × List Bool) × ℕ) × ℕ) × ℕ ↦
          decide (w.1.2 ≤ w.2) && (w.1.1.1.1.getD w.2 false && w.1.1.1.2.getD w.2 false)) :=
      (ple (pfst.comp psnd) psnd).and
        ((((pfst.comp pfst).comp pfst).prodMk psnd).comp hmatAt)
    exact hB.exists_lt hP
  have hstart : ComputableInPolyTime encSPI unaryUnit
      (fun q : (List Bool × List Bool) × ℕ ↦
        ((List.range q.2).filter fun s ↦
          (List.range q.2).any fun p ↦
            decide (s ≤ p) && (q.1.1.getD p false && q.1.2.getD p false)).length) :=
    (psnd (ea := encSP) (eb := unaryUnit)).count_lt hhasMat
  let encSPIRT := encodeProdList encSPIR unaryUnit
  have hstIdx : ComputableInPolyTime encSPIRT unaryUnit
      (fun w : (((List Bool × List Bool) × ℕ) × ℕ) × ℕ ↦
        ((List.range w.1.1.2).filter fun s ↦
          (List.range w.1.1.2).any fun p ↦
            decide (s ≤ p) && (w.1.1.1.1.getD p false && w.1.1.1.2.getD p false)).length + w.2) :=
    padd ((pfst.comp pfst).comp hstart) psnd
  have hpairTok : ComputableInPolyTime encSPIRT (id : List Bool → List Bool)
      (fun w : (((List Bool × List Bool) × ℕ) × ℕ) × ℕ ↦
        let st := ((List.range w.1.1.2).filter fun s ↦
          (List.range w.1.1.2).any fun p ↦
            decide (s ≤ p) && (w.1.1.1.1.getD p false && w.1.1.1.2.getD p false)).length
        [w.1.1.1.1.getD (st + w.2) false, w.1.1.1.2.getD (st + w.2) false]) :=
    ((pgetD (((pfst.comp pfst).comp pfst).comp sp1) hstIdx).prodMk
      (((pgetD (((pfst.comp pfst).comp pfst).comp sp2) hstIdx).prodMk
        (pconst [])).comp computableInPolyTime_list_cons)).comp
      computableInPolyTime_list_cons
  have hslice : ComputableInPolyTime encSPIR (id : List Bool → List Bool)
      (fun q : ((List Bool × List Bool) × ℕ) × ℕ ↦
        (List.range (q.1.2 - ((List.range q.1.2).filter fun s ↦
          (List.range q.1.2).any fun p ↦
            decide (s ≤ p) && (q.1.1.1.getD p false && q.1.1.2.getD p false)).length)).flatMap
          fun t ↦
            let st := ((List.range q.1.2).filter fun s ↦
              (List.range q.1.2).any fun p ↦
                decide (s ≤ p) && (q.1.1.1.getD p false && q.1.1.2.getD p false)).length
            [q.1.1.1.getD (st + t) false, q.1.1.2.getD (st + t) false]) :=
    (psub (pfst.comp psnd) (pfst.comp hstart)).build_flatMap_bool hpairTok
  have hrep : ComputableInPolyTime encSPI (id : List Bool → List Bool)
      (fun q : (List Bool × List Bool) × ℕ ↦
        (List.range (k ^ 2)).flatMap fun r ↦
          ((List.range (q.2 - ((List.range q.2).filter fun s ↦
            (List.range q.2).any fun p ↦
              decide (s ≤ p) && (q.1.1.getD p false && q.1.2.getD p false)).length)).flatMap
            fun t ↦
              let st := ((List.range q.2).filter fun s ↦
                (List.range q.2).any fun p ↦
                  decide (s ≤ p) && (q.1.1.getD p false && q.1.2.getD p false)).length
              [q.1.1.getD (st + t) false, q.1.2.getD (st + t) false]) ++
            (if r + 1 < k ^ 2 then [true, false] else [])) := by
    refine ((pconst (k ^ 2)).build_flatMap_bool
      ((hslice.prodMk
        (ComputableInPolyTime.ite (plt (padd psnd (pconst 1)) (pconst (k ^ 2)))
          (pconst [true, false]) (pconst []))).comp computableInPolyTime_list_append)).of_eq
      fun _ ↦ by simp [Function.comp_apply]
  have hchunk : ComputableInPolyTime encSPI (id : List Bool → List Bool)
      (fun q : (List Bool × List Bool) × ℕ ↦
        if q.2 < q.1.1.length ∧ !(q.1.1.getD q.2 false && q.1.2.getD q.2 false) then []
        else
          ((List.range (k ^ 2)).flatMap fun r ↦
            ((List.range (q.2 - ((List.range q.2).filter fun s ↦
              (List.range q.2).any fun p ↦
                decide (s ≤ p) && (q.1.1.getD p false && q.1.2.getD p false)).length)).flatMap
              fun t ↦
                let st := ((List.range q.2).filter fun s ↦
                  (List.range q.2).any fun p ↦
                    decide (s ≤ p) && (q.1.1.getD p false && q.1.2.getD p false)).length
                [q.1.1.getD (st + t) false, q.1.2.getD (st + t) false]) ++
              (if r + 1 < k ^ 2 then [true, false] else [])) ++
            (if q.2 < q.1.1.length then [true, true] else [])) := by
    refine (ComputableInPolyTime.ite
      ((plt psnd (pfst.comp hlenSP)).and hmatAt.not)
      (pconst [])
      ((hrep.prodMk
        (ComputableInPolyTime.ite (plt psnd (pfst.comp hlenSP))
          (pconst [true, true]) (pconst []))).comp
        computableInPolyTime_list_append)).of_eq fun q ↦ ?_
    simp [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
  have hraw : ComputableInPolyTime encL (id : List Bool → List Bool) (expandBlocksRaw k) := by
    refine (hsp.comp ((padd hlenSP (pconst 1)).build_flatMap_bool hchunk)).of_eq fun L ↦ ?_
    simp only [Function.comp_apply, toSymPair, List.length_map, expandBlocksRaw]
    refine List.flatMap_congr fun i _ ↦ ?_
    have hmat_iff : ∀ p : ℕ,
        (symBit1 (L.getD p .bit0) && symBit2 (L.getD p .bit0)) =
          decide (L.getD p .bit0 = .matSep) := fun p ↦ by
      cases L.getD p .bit0 <;> rfl
    simp only [symPair_bit1_getD, symPair_bit2_getD, hmat_iff]
    change (if i < L.length ∧ (!(decide (L.getD i .bit0 = .matSep))) = true then [] else _) = _
    by_cases hcond : i < L.length ∧ L.getD i .bit0 ≠ .matSep
    · have hcond' : i < L.length ∧ (!(decide (L.getD i .bit0 = .matSep))) = true := by
        simpa using hcond
      rw [ite_eq_left hcond', ite_eq_left hcond]
    · have hcond' : ¬(i < L.length ∧ (!(decide (L.getD i .bit0 = .matSep))) = true) := by
        simpa using hcond
      rw [ite_eq_right hcond', ite_eq_right hcond]
      rfl
  exact (hraw.comp computableInPolyTime_pairDecode).comp (computableInPolyTime_map sumToTropSym)

private lemma encodeBinMatMaxPlus_constMatMaxPlus (k a : ℕ) :
    encodeBinMatMaxPlus (constMatMaxPlus k a) =
      joinSep .entrySep (List.replicate (k ^ 2) (encodeBinNatSym a)) := by
  rw [encodeBinMatMaxPlus_def]
  congr 1
  have hconst : matRowMajorList (constMatMaxPlus k a) = List.replicate (k ^ 2) a := by
    have hflat : ∀ l : List (Fin k),
        (l.flatMap fun i ↦ (List.finRange k).map fun j ↦ constMatMaxPlus k a i j) =
        List.replicate (l.length * k) a := fun l ↦ by
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.flatMap_cons, ih]
        have hrow : ((List.finRange k).map fun j ↦ constMatMaxPlus k a x j) =
            List.replicate k a := by
          apply List.ext_getElem (by simp) fun j hj _ ↦ by simp
        rw [hrow, List.length_cons, Nat.add_one_mul, add_comm, List.replicate_add]
    change ((List.finRange k).flatMap
        fun i ↦ (List.finRange k).map fun j ↦ constMatMaxPlus k a i j) = _
    rw [hflat, List.length_finRange, ← sq]
  rw [hconst, List.map_replicate]

private lemma encodeBinMatMaxTimes_constMatMaxTimes (k : ℕ) (a : ℕ+) :
    encodeBinMatMaxTimes (constMatMaxTimes k a) =
      joinSep .entrySep (List.replicate (k ^ 2) (encodeBinNatSym (a : ℕ))) := by
  rw [encodeBinMatMaxTimes_def]
  congr 1
  have hconst : matRowMajorList (constMatMaxTimes k a) = List.replicate (k ^ 2) a := by
    have hflat : ∀ l : List (Fin k),
        (l.flatMap fun i ↦ (List.finRange k).map fun j ↦ constMatMaxTimes k a i j) =
        List.replicate (l.length * k) a := fun l ↦ by
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.flatMap_cons, ih]
        have hrow : ((List.finRange k).map fun j ↦ constMatMaxTimes k a x j) =
            List.replicate k a := by
          apply List.ext_getElem (by simp) fun j hj _ ↦ by simp
        rw [hrow, List.length_cons, Nat.add_one_mul, add_comm, List.replicate_add]
    change ((List.finRange k).flatMap
        fun i ↦ (List.finRange k).map fun j ↦ constMatMaxTimes k a i j) = _
    rw [hflat, List.length_finRange, ← sq]
  rw [hconst, List.map_replicate]

private lemma encodeBinMaxPlusInst_constInstMaxPlus (k : ℕ) (I : TropInst ℕ) :
    encodeBinMaxPlusInst k (constInstMaxPlus k I) = expandBlocksSym k (encodeBinNatInst I) := by
  rw [encodeBinNatInst_def, expandBlocksSym_joinSep k _ (by simp) (fun b hb ↦ by
    simp only [List.mem_map] at hb
    rcases hb with ⟨a, _, rfl⟩
    intro hm
    simp only [encodeBinNatSym_def, List.mem_map] at hm
    rcases hm with ⟨x, _, hx⟩
    cases x <;> cases hx)]
  rw [encodeBinMaxPlusInst_def, constInstMaxPlus_weights, constInstMaxPlus_target]
  simp [List.map_map, Function.comp_def, encodeBinMatMaxPlus_constMatMaxPlus]

private lemma encodeBinMaxTimesInst_constInstMaxTimes (k : ℕ) (I : TropInst ℕ+) :
    encodeBinMaxTimesInst k (constInstMaxTimes k I) =
      expandBlocksSym k (encodeBinPNatInst I) := by
  rw [encodeBinPNatInst_def, expandBlocksSym_joinSep k _ (by simp) (fun b hb ↦ by
    simp only [List.mem_map] at hb
    rcases hb with ⟨a, _, rfl⟩
    intro hm
    simp only [encodeBinNatSym_def, List.mem_map] at hm
    rcases hm with ⟨x, _, hx⟩
    cases x <;> cases hx)]
  rw [encodeBinMaxTimesInst_def, constInstMaxTimes_weights, constInstMaxTimes_target]
  simp [List.map_map, Function.comp_def, encodeBinMatMaxTimes_constMatMaxTimes]

/-- Polynomial-time many-one reduction from `natAddSemigroupSSP` to `sspMaxPlus k` via the
constant-matrix embedding `constInstMaxPlus k`. -/
theorem polyTimeManyOneReducible_natAddSemigroupSSP_sspMaxPlus (k : ℕ) [NeZero k] :
    PolyTimeManyOneReducible encodeBinNatInst (encodeBinMaxPlusInst k)
      natAddSemigroupSSP (sspMaxPlus k) :=
  polyTimeManyOneReducible_iff.mpr
    ⟨constInstMaxPlus k,
      (computableInPolyTime_expandBlocksSym k).reencode (encodeBinMaxPlusInst_constInstMaxPlus k),
      fun I ↦ (constInstMaxPlus_mem_sspMaxPlus_iff k I).symm⟩

/-- Polynomial-time many-one reduction from `natAddSemigroupKP` to `kpMaxPlus k` via the
constant-matrix embedding `constInstMaxPlus k`. -/
theorem polyTimeManyOneReducible_natAddSemigroupKP_kpMaxPlus (k : ℕ) [NeZero k] :
    PolyTimeManyOneReducible encodeBinNatInst (encodeBinMaxPlusInst k)
      natAddSemigroupKP (kpMaxPlus k) :=
  polyTimeManyOneReducible_iff.mpr
    ⟨constInstMaxPlus k,
      (computableInPolyTime_expandBlocksSym k).reencode (encodeBinMaxPlusInst_constInstMaxPlus k),
      fun I ↦ (constInstMaxPlus_mem_kpMaxPlus_iff k I).symm⟩

/-- Polynomial-time many-one reduction from `pnatMulSemigroupSSP` to `sspMaxTimes k` via the
constant-matrix embedding `constInstMaxTimes k`. -/
theorem polyTimeManyOneReducible_pnatMulSemigroupSSP_sspMaxTimes (k : ℕ) [NeZero k] :
    PolyTimeManyOneReducible encodeBinPNatInst (encodeBinMaxTimesInst k)
      pnatMulSemigroupSSP (sspMaxTimes k) :=
  polyTimeManyOneReducible_iff.mpr
    ⟨constInstMaxTimes k,
      (computableInPolyTime_expandBlocksSym k).reencode (encodeBinMaxTimesInst_constInstMaxTimes k),
      fun I ↦ (constInstMaxTimes_mem_sspMaxTimes_iff k I).symm⟩

/-- Polynomial-time many-one reduction from `pnatMulSemigroupKP` to `kpMaxTimes k` via the
constant-matrix embedding `constInstMaxTimes k`. -/
theorem polyTimeManyOneReducible_pnatMulSemigroupKP_kpMaxTimes (k : ℕ) [NeZero k] :
    PolyTimeManyOneReducible encodeBinPNatInst (encodeBinMaxTimesInst k)
      pnatMulSemigroupKP (kpMaxTimes k) :=
  polyTimeManyOneReducible_iff.mpr
    ⟨constInstMaxTimes k,
      (computableInPolyTime_expandBlocksSym k).reencode (encodeBinMaxTimesInst_constInstMaxTimes k),
      fun I ↦ (constInstMaxTimes_mem_kpMaxTimes_iff k I).symm⟩

end Papers.arxiv_2503_09983


