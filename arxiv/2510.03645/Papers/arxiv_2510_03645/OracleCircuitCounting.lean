module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "The power of quantum circuits in sampling", arXiv:2510.03645,
   https://arxiv.org/abs/2510.03645. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Complexity
public import Papers.arxiv_2510_03645.Defs
public import Papers.arxiv_2510_03645.PairwiseExtraction

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle Averaging, Input-Pruned Canonicalization, and Counting of Oracle Circuits

This module provides the probability-averaging, TV-distance invariance, input-pruning, arity
canonicalization, and cardinality counting lemmas for Boolean oracle circuits
`Circuit oracleSignature l N` used in the union bound of Theorem `thm:classical-lb-hitting`
(`HittingProof.tex:663-668`).

## Main definitions

* `Papers.arxiv_2510_03645.fixedArityOracleSig`: Boolean De Morgan signature augmented with a
  single oracle gate of fixed arity `r`.
* `Papers.arxiv_2510_03645.CanonCircuitSpace`: finite space of input-pruned, fixed-arity oracle
  circuits of size at most `s`.
* `Papers.arxiv_2510_03645.canonSpaceToOracleCircuit`: embedding of `CanonCircuitSpace r s N`
  into `Circuit oracleSignature (s * max 2 r + N + 1) N`.

## Main results

* `Papers.arxiv_2510_03645.unifProb_eq_avg_embedOracle`,
  `Papers.arxiv_2510_03645.unifProb_le_of_embedOracle`,
  `Papers.arxiv_2510_03645.unifProb_comp_enc`: uniform Boolean oracle decomposition along any
  injective symbol encoding `enc : κ₁ → κ₂`.
* `Papers.arxiv_2510_03645.tvDist_map_equiv`: bijective pushforward invariance of TV distance.
* `Papers.arxiv_2510_03645.exists_canonical_circuit_equiv`: every size-`≤ s` oracle circuit
  `G : Circuit oracleSignature l N` (for arbitrary `l : ℕ`) has an element in
  `CanonCircuitSpace r s N` inducing the exact same output distribution under every `r`-bit oracle.
* `Papers.arxiv_2510_03645.card_canonCircuitSpace_le`: explicit upper bound
  `(s + 1) * (6 * (s * max 2 r + N + s + 2) ^ max 2 r) ^ s * (s * max 2 r + N + s + 2) ^ N`.
-/

public section

namespace Papers.arxiv_2510_03645

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability
open scoped Cslib.Probability.PMF ENNReal NNReal

/-! ### 1. Boolean oracle averaging and TV-distance bijective invariance -/

section OracleAveraging

/-- Averaging over background oracle bits outside `Set.range enc`: if `enc : κ₁ → κ₂` is injective,
then `unifProb P` on `κ₂ → Bool` equals the average over `O_rest : κ₂ → Bool` of
`unifProb (fun O => P (embedOracle enc O_rest O))`. -/
theorem unifProb_eq_avg_embedOracle {κ₁ κ₂ : Type*}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {enc : κ₁ → κ₂} (henc : Function.Injective enc)
    (P : (κ₂ → Bool) → Prop) [DecidablePred P]
    [∀ O_rest, DecidablePred (fun O : κ₁ → Bool => P (embedOracle enc O_rest O))] :
    unifProb P =
      (∑ O_rest : κ₂ → Bool, unifProb (fun O : κ₁ → Bool => P (embedOracle enc O_rest O))) /
        (Fintype.card (κ₂ → Bool) : ℝ) := by
  classical
  simp only [unifProb_eq]
  rw [← Finset.sum_div, div_div]
  have hsum_eq : ∑ O_rest : κ₂ → Bool,
      ((Finset.univ.filter fun O : κ₁ → Bool => P (embedOracle enc O_rest O)).card : ℝ) =
      (Fintype.card (κ₁ → Bool) : ℝ) *
        ((Finset.univ.filter fun O_bool : κ₂ → Bool => P O_bool).card : ℝ) := by
    have hnat : ∑ O_rest : κ₂ → Bool,
        (Finset.univ.filter fun O : κ₁ → Bool => P (embedOracle enc O_rest O)).card =
        Fintype.card (κ₁ → Bool) *
          (Finset.univ.filter fun O_bool : κ₂ → Bool => P O_bool).card := by
      let S := (Finset.univ : Finset ((κ₂ → Bool) × (κ₁ → Bool))).filter fun p =>
        P (embedOracle enc p.1 p.2)
      have hS1 : S.card = ∑ O_rest : κ₂ → Bool,
          (Finset.univ.filter fun O : κ₁ → Bool => P (embedOracle enc O_rest O)).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun O_rest _ => ?_
        rw [Finset.card_filter]
      rw [← hS1]
      have hfib : S.card = ∑ O_bool ∈ Finset.univ.filter P,
          (S.filter fun p => embedOracle enc p.1 p.2 = O_bool).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
          (g := fun p : (κ₂ → Bool) × (κ₁ → Bool) => embedOracle enc p.1 p.2)
          (t := Finset.univ.filter P)
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)]
        refine Finset.sum_congr rfl fun O_bool _ => by simp [S]
      rw [hfib]
      have hfiber_card : ∀ O_bool ∈ Finset.univ.filter P,
          (S.filter fun p => embedOracle enc p.1 p.2 = O_bool).card =
            Fintype.card (κ₁ → Bool) := by
        intro O_bool hO
        have hPO : P O_bool := (Finset.mem_filter.mp hO).2
        let mkPair : (κ₁ → Bool) → (κ₂ → Bool) × (κ₁ → Bool) := fun f =>
          (embedOracle enc O_bool f, O_bool ∘ enc)
        have hbij : (S.filter fun p => embedOracle enc p.1 p.2 = O_bool) =
            Finset.univ.image mkPair := by
          ext ⟨O_rest, O⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, mkPair]
          constructor
          · rintro ⟨_, hemb⟩
            refine ⟨O_rest ∘ enc, ?_⟩
            apply Prod.ext
            · funext b
              dsimp only
              by_cases h : ∃ s : κ₁, enc s = b
              · rcases h with ⟨s, rfl⟩
                rw [embedOracle_apply_enc henc]
                rfl
              · rw [embedOracle_apply_not_mem_range enc _ _ h]
                have hb := congrFun hemb b
                rw [embedOracle_apply_not_mem_range enc _ _ h] at hb
                exact hb.symm
            · funext s
              have hb := congrFun hemb (enc s)
              rw [embedOracle_apply_enc henc] at hb
              exact hb.symm
          · rintro ⟨f, hpair⟩
            rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
            have hemb : embedOracle enc (embedOracle enc O_bool f) (O_bool ∘ enc) = O_bool := by
              funext b
              by_cases h : ∃ s : κ₁, enc s = b
              · rcases h with ⟨s, rfl⟩
                rw [embedOracle_apply_enc henc]
                rfl
              · rw [embedOracle_apply_not_mem_range enc _ _ h,
                  embedOracle_apply_not_mem_range enc _ _ h]
            exact ⟨hemb.symm ▸ hPO, hemb⟩
        rw [hbij, Finset.card_image_of_injective]
        · rw [Finset.card_univ]
        · intro f₁ f₂ heq
          have h1 := congrArg Prod.fst heq
          funext s
          have hb := congrFun h1 (enc s)
          simp only [mkPair] at hb
          rw [embedOracle_apply_enc henc, embedOracle_apply_enc henc] at hb
          exact hb
      rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul, mul_comm]
    exact_mod_cast hnat
  rw [hsum_eq]
  have h1ne : (Fintype.card (κ₁ → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2ne : (Fintype.card (κ₂ → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [h1ne, h2ne]

theorem unifProb_le_of_embedOracle {κ₁ κ₂ : Type*}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {enc : κ₁ → κ₂} (henc : Function.Injective enc)
    {P : (κ₂ → Bool) → Prop} [DecidablePred P]
    [∀ O_rest, DecidablePred (fun O : κ₁ → Bool => P (embedOracle enc O_rest O))]
    {p : ℝ}
    (h : ∀ O_rest : κ₂ → Bool, unifProb (fun O : κ₁ → Bool => P (embedOracle enc O_rest O)) ≤ p) :
    unifProb P ≤ p := by
  rw [unifProb_eq_avg_embedOracle henc P]
  have hpos : (0 : ℝ) < Fintype.card (κ₂ → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hpos]
  calc ∑ O_rest : κ₂ → Bool, unifProb (fun O : κ₁ → Bool => P (embedOracle enc O_rest O))
      ≤ ∑ _O_rest : κ₂ → Bool, p := Finset.sum_le_sum fun O_rest _ => h O_rest
    _ = p * (Fintype.card (κ₂ → Bool) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem unifProb_comp_enc {κ₁ κ₂ : Type*}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {enc : κ₁ → κ₂} (henc : Function.Injective enc)
    (Q : (κ₁ → Bool) → Prop) [DecidablePred Q]
    [DecidablePred (fun O_bool : κ₂ → Bool => Q (O_bool ∘ enc))] :
    unifProb (fun O_bool : κ₂ → Bool => Q (O_bool ∘ enc)) = unifProb Q := by
  classical
  rw [unifProb_eq_avg_embedOracle henc (fun O_bool : κ₂ → Bool => Q (O_bool ∘ enc))]
  have hconst : ∀ O_rest : κ₂ → Bool,
      unifProb (fun O : κ₁ → Bool => Q ((embedOracle enc O_rest O) ∘ enc)) = unifProb Q := by
    intro O_rest
    refine unifProb_congr fun O => ?_
    have hcomp : embedOracle enc O_rest O ∘ enc = O := funext fun s =>
      embedOracle_apply_enc henc O_rest O s
    rw [hcomp]
  rw [Finset.sum_congr rfl fun O_rest _ => hconst O_rest, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Pushing forward two distributions along a bijection preserves TV distance. -/
theorem tvDist_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p q : PMF α) :
    tvDist (p.map e) (q.map e) = tvDist p q := by
  classical
  have h1 : ENNReal.ofReal (tvDist (p.map e) (q.map e)) =
      ENNReal.ofReal (tvDist p q) := by
    rw [Cslib.Probability.PMF.ofReal_dist, Cslib.Probability.PMF.ofReal_dist]
    rw [tsum_fintype, tsum_fintype, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpe : (p.map e) (e a) = p a := by
      rw [PMF.map_apply, tsum_eq_single a]
      · simp
      · intro a' hne
        simp [e.injective.ne hne.symm]
    have hqe : (q.map e) (e a) = q a := by
      rw [PMF.map_apply, tsum_eq_single a]
      · simp
      · intro a' hne
        simp [e.injective.ne hne.symm]
    rw [hpe, hqe]
  exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg).mp h1

/-- Pushing forward `Unif(B → Bool)` along coordinate restriction `y ↦ y ∘ ι` for an injection
`ι : A → B` yields `Unif(A → Bool)`. -/
private theorem uniform_map_comp_injective {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ι : A → B} (hι : Function.Injective ι) :
    (Cslib.Probability.PMF.uniformOfFintype (B → Bool)).map (fun y a => y (ι a)) =
      Cslib.Probability.PMF.uniformOfFintype (A → Bool) := by
  classical
  ext u
  rw [PMF.map_apply, tsum_fintype]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const, nsmul_eq_mul]
  let rest := {b : B // b ∉ Set.range ι}
  have hfib_card : (Finset.univ.filter fun y : B → Bool => u = fun a => y (ι a)).card =
      Fintype.card (rest → Bool) := by
    refine Finset.card_bij (fun y _ b => y b.1) (fun _ _ => Finset.mem_univ _)
      (fun y₁ hy₁ y₂ hy₂ heq => ?_) (fun z _ => ?_)
    · have h1 := (Finset.mem_filter.mp hy₁).2
      have h2 := (Finset.mem_filter.mp hy₂).2
      funext b
      by_cases hb : b ∈ Set.range ι
      · rcases hb with ⟨a, rfl⟩
        exact (congrFun h1 a).symm.trans (congrFun h2 a)
      · exact congrFun heq ⟨b, hb⟩
    · refine ⟨fun b => if h : ∃ a : A, ι a = b then u h.choose else z ⟨b, fun hr => h hr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · funext a
        have h : ∃ a' : A, ι a' = ι a := ⟨a, rfl⟩
        simp only [h, ↓reduceDIte]
        exact congrArg u (hι h.choose_spec).symm
      · funext ⟨b, hb⟩
        have h : ¬∃ a : A, ι a = b := hb
        simp only [h, ↓reduceDIte]
  rw [hfib_card]
  have hcardB : Fintype.card B = Fintype.card A + Fintype.card rest := by
    have hle : Fintype.card A ≤ Fintype.card B := Fintype.card_le_of_injective ι hι
    have h1 := Fintype.card_subtype_compl (p := fun b : B => b ∈ Set.range ι)
    have h2 : Fintype.card {b : B // b ∈ Set.range ι} = Fintype.card A := by
      exact (Fintype.card_of_bijective (f := fun a : A => (⟨ι a, a, rfl⟩ : {b // b ∈ Set.range ι}))
        ⟨fun a₁ a₂ h => hι (congrArg Subtype.val h), fun ⟨_, a, rfl⟩ => ⟨a, rfl⟩⟩).symm
    change Fintype.card B = Fintype.card A + Fintype.card {b : B // b ∉ Set.range ι}
    omega
  have hmul_card : Fintype.card (B → Bool) =
      Fintype.card (A → Bool) * Fintype.card (rest → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_bool, hcardB, pow_add]
  rw [hmul_card, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
  rw [mul_comm ((Fintype.card (A → Bool) : ℝ≥0∞)⁻¹), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

end OracleAveraging

/-! ### 2. Fixed-arity canonicalization, input pruning, and oracle circuit counting -/

section CanonicalCircuits

/-- De Morgan basis augmented with a single oracle gate of fixed arity `r`. -/
abbrev fixedArityOracleSig (r : ℕ) : Signature :=
  ⟨Op ⊕ Unit, fun
    | .inl op => signature.Arity op
    | .inr () => r⟩

private def fixedArityInterp (r : ℕ) (O : BitString r → Bool) :
    Interpretation (fixedArityOracleSig r) Bool
  | .inl op, x => interpretation op x
  | .inr (), x => O x

private def fixedArityToOracleLine (r : ℕ) {l k : ℕ}
    (line : Line (fixedArityOracleSig r) l k) : Line oracleSignature l k :=
  match line.op, line.wires with
  | .inl op, w => ⟨.base op, w⟩
  | .inr (), w => ⟨.query r, w⟩

private def fixedArityToOracleProgram (r : ℕ) {l g : ℕ} :
    Program (fixedArityOracleSig r) l g → Program oracleSignature l g
  | .empty => .empty
  | .gate p line => .gate (fixedArityToOracleProgram r p) (fixedArityToOracleLine r line)

private def fixedArityToOracleCircuit (r : ℕ) {l N : ℕ}
    (C : Circuit (fixedArityOracleSig r) l N) : Circuit oracleSignature l N where
  size := C.size
  program := fixedArityToOracleProgram r C.program
  outputs := C.outputs

private theorem eval_fixedArityToOracleProgram (r : ℕ) {l g : ℕ}
    (p : Program (fixedArityOracleSig r) l g) (O : BitString r → Bool) (x : BitString l) :
    (fixedArityToOracleProgram r p).eval (fixedOracleInterp r O) x =
      p.eval (fixedArityInterp r O) x := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    simp only [fixedArityToOracleProgram, Program.eval, ih]
    rcases line with ⟨op, w⟩
    cases op with
    | inl op =>
      funext i
      refine Fin.lastCases ?_ (fun _ => by simp) i
      simp [fixedArityToOracleLine, Line.eval, fixedOracleInterp_base, fixedArityInterp]
    | inr u =>
      cases u
      funext i
      refine Fin.lastCases ?_ (fun _ => by simp) i
      simp [fixedArityToOracleLine, Line.eval, fixedOracleInterp_query, fixedArityInterp]

private theorem eval_fixedArityToOracleCircuit (r : ℕ) {l N : ℕ}
    (C : Circuit (fixedArityOracleSig r) l N) (O : BitString r → Bool) (x : BitString l) :
    (fixedArityToOracleCircuit r C).eval (fixedOracleInterp r O) x =
      C.eval (fixedArityInterp r O) x := by
  simp only [Circuit.eval, Program.trace, fixedArityToOracleCircuit,
    eval_fixedArityToOracleProgram]

private def canonLine (r : ℕ) {l k : ℕ} (line : Line oracleSignature l k) :
    Line (fixedArityOracleSig r) l k :=
  match line.op, line.wires with
  | .base op, w => ⟨.inl op, w⟩
  | .query q, w =>
    if h : q = r then ⟨.inr (), w ∘ Fin.cast h.symm⟩
    else ⟨.inl (.const false), Fin.elim0⟩

private def canonProgram (r : ℕ) {l g : ℕ} :
    Program oracleSignature l g → Program (fixedArityOracleSig r) l g
  | .empty => .empty
  | .gate p line => .gate (canonProgram r p) (canonLine r line)

private def canonCircuit (r : ℕ) {l N : ℕ} (G : Circuit oracleSignature l N) :
    Circuit (fixedArityOracleSig r) l N where
  size := G.size
  program := canonProgram r G.program
  outputs := G.outputs

private theorem eval_canonProgram (r : ℕ) {l g : ℕ} (p : Program oracleSignature l g)
    (O : BitString r → Bool) (x : BitString l) :
    (canonProgram r p).eval (fixedArityInterp r O) x = p.eval (fixedOracleInterp r O) x := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    simp only [canonProgram, Program.eval, ih]
    rcases line with ⟨op, w⟩
    cases op with
    | base op =>
      funext i
      refine Fin.lastCases ?_ (fun _ => by simp) i
      simp [canonLine, Line.eval, fixedArityInterp, fixedOracleInterp_base]
    | query q =>
      simp only [canonLine]
      split_ifs with h
      · funext i
        refine Fin.lastCases ?_ (fun _ => by simp) i
        simp [Line.eval, fixedArityInterp, fixedOracleInterp_query, h, Function.comp_assoc]
      · funext i
        refine Fin.lastCases ?_ (fun _ => by simp) i
        simp [Line.eval, fixedArityInterp, fixedOracleInterp_query, h, interpretation]

private theorem eval_canonCircuit (r : ℕ) {l N : ℕ} (G : Circuit oracleSignature l N)
    (O : BitString r → Bool) (x : BitString l) :
    (canonCircuit r G).eval (fixedArityInterp r O) x = G.eval (fixedOracleInterp r O) x := by
  simp only [Circuit.eval, Program.trace, canonCircuit, eval_canonProgram]

private theorem arity_fixedArityOracleSig_le (r : ℕ) (op : (fixedArityOracleSig r).Op) :
    (fixedArityOracleSig r).Arity op ≤ max 2 r := by
  cases op with
  | inl o => cases o <;> simp
  | inr u => cases u; simp

private def lineInputs {r l k : ℕ} (line : Line (fixedArityOracleSig r) l k) : Finset (Fin l) :=
  Finset.univ.biUnion fun a => match line.wires a with
    | .input i => {i}
    | .gate _ => ∅

private theorem card_lineInputs_le {r l k : ℕ} (line : Line (fixedArityOracleSig r) l k) :
    (lineInputs line).card ≤ max 2 r := by
  unfold lineInputs
  calc (Finset.univ.biUnion fun a =>
          match line.wires a with | .input i => ({i} : Finset (Fin l)) | .gate _ => ∅).card
      ≤ ∑ a : Fin ((fixedArityOracleSig r).Arity line.op),
          (match line.wires a with | .input i => ({i} : Finset (Fin l)) | .gate _ => ∅).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _a : Fin ((fixedArityOracleSig r).Arity line.op), 1 := by
        refine Finset.sum_le_sum fun a _ => ?_
        cases line.wires a <;> simp
    _ = (fixedArityOracleSig r).Arity line.op := by simp
    _ ≤ max 2 r := arity_fixedArityOracleSig_le r line.op

private def programInputs {r l : ℕ} : {g : ℕ} → Program (fixedArityOracleSig r) l g → Finset (Fin l)
  | _, .empty => ∅
  | _, .gate p line => programInputs p ∪ lineInputs line

private theorem card_programInputs_le {r l g : ℕ} (p : Program (fixedArityOracleSig r) l g) :
    (programInputs p).card ≤ g * max 2 r := by
  induction p with
  | empty => simp [programInputs]
  | gate p line ih =>
    simp only [programInputs]
    calc (programInputs p ∪ lineInputs line).card
        ≤ (programInputs p).card + (lineInputs line).card := Finset.card_union_le _ _
      _ ≤ _ * max 2 r + max 2 r := Nat.add_le_add ih (card_lineInputs_le line)
      _ = (_ + 1) * max 2 r := by ring

private def circuitInputs {r l N : ℕ} (C : Circuit (fixedArityOracleSig r) l N) : Finset (Fin l) :=
  programInputs C.program ∪
    Finset.univ.biUnion fun j : Fin N => match C.outputs j with
      | .input i => {i}
      | .gate _ => ∅

private theorem card_circuitInputs_le {r l N : ℕ} (C : Circuit (fixedArityOracleSig r) l N) :
    (circuitInputs C).card ≤ C.size * max 2 r + N := by
  unfold circuitInputs
  let fOut : Fin N → Finset (Fin l) := fun j =>
    match C.outputs j with | .input i => {i} | .gate _ => ∅
  have hout : (Finset.univ.biUnion fOut).card ≤ N := by
    calc (Finset.univ.biUnion fOut).card
        ≤ ∑ j : Fin N, (fOut j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin N, 1 := Finset.sum_le_sum fun j _ => by
            dsimp only [fOut]
            cases C.outputs j <;> simp
      _ = N := by simp
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (card_programInputs_le C.program) hout)

private theorem eval_program_congr_inputs {r l g : ℕ} (p : Program (fixedArityOracleSig r) l g)
    (I : Interpretation (fixedArityOracleSig r) Bool) {x₁ x₂ : BitString l}
    (h : ∀ i ∈ programInputs p, x₁ i = x₂ i) :
    p.eval I x₁ = p.eval I x₂ := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    have hp : p.eval I x₁ = p.eval I x₂ :=
      ih fun i hi => h i (Finset.mem_union_left _ hi)
    simp only [Program.eval, hp]
    funext idx
    refine Fin.lastCases ?_ (fun _ => by simp) idx
    simp only [Fin.lastCases_last, Line.eval]
    congr 1
    funext a
    cases hw : line.wires a with
    | gate j => simp [Wire.elim, hw]
    | input i =>
      simp only [Function.comp_apply, Wire.elim, hw]
      refine h i (Finset.mem_union_right _ ?_)
      refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ?_⟩
      simp [hw]

private theorem eval_circuit_congr_inputs {r l N : ℕ} (C : Circuit (fixedArityOracleSig r) l N)
    (I : Interpretation (fixedArityOracleSig r) Bool) {x₁ x₂ : BitString l}
    (h : ∀ i ∈ circuitInputs C, x₁ i = x₂ i) :
    C.eval I x₁ = C.eval I x₂ := by
  have hp : C.program.eval I x₁ = C.program.eval I x₂ :=
    eval_program_congr_inputs C.program I fun i hi => h i (Finset.mem_union_left _ hi)
  funext j
  simp only [Circuit.eval, Program.trace, Function.comp_apply, hp]
  cases ho : C.outputs j with
  | gate k => simp [Wire.elim]
  | input i =>
    simp only [Wire.elim]
    refine h i (Finset.mem_union_right _ ?_)
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
    simp [ho]

/-- Finite space of input-pruned, fixed-arity oracle circuits of size at most `s`. -/
abbrev CanonCircuitSpace (r s N : ℕ) : Type :=
  Σ g : Fin (s + 1),
    Program (fixedArityOracleSig r) (s * max 2 r + N + 1) g.val ×
      (Fin N → Wire (s * max 2 r + N + 1) g.val)

/-- Interpret an element of `CanonCircuitSpace r s N` as an oracle circuit. -/
def canonSpaceToOracleCircuit {r s N : ℕ} (c : CanonCircuitSpace r s N) :
    Circuit oracleSignature (s * max 2 r + N + 1) N :=
  fixedArityToOracleCircuit r { size := c.1.val, program := c.2.1, outputs := c.2.2 }

theorem size_canonSpaceToOracleCircuit_le {r s N : ℕ} (c : CanonCircuitSpace r s N) :
    (canonSpaceToOracleCircuit c).size ≤ s :=
  Nat.le_of_lt_succ c.1.isLt

/-- **Input pruning & arity canonicalization**: every size-`≤ s` oracle circuit
`G : Circuit oracleSignature l N` (for any `l : ℕ`) has a representative
`c : CanonCircuitSpace r s N` inducing the same output distribution under every `r`-bit oracle. -/
theorem exists_canonical_circuit_equiv {r l N s : ℕ}
    (G : Circuit oracleSignature l N) (hG : G.size ≤ s) :
    ∃ c : CanonCircuitSpace r s N, ∀ O : BitString r → Bool,
      (canonSpaceToOracleCircuit c).outputDist (fixedOracleInterp r O) =
        G.outputDist (fixedOracleInterp r O) := by
  classical
  let C₀ : Circuit (fixedArityOracleSig r) l N := canonCircuit r G
  let U : Finset (Fin l) := circuitInputs C₀
  let l₀ : ℕ := s * max 2 r + N + 1
  have hC₀_size : C₀.size = G.size := rfl
  have hU_le : U.card ≤ l₀ := by
    have h1 := card_circuitInputs_le C₀
    have h2 : C₀.size * max 2 r ≤ s * max 2 r := Nat.mul_le_mul_right _ (hC₀_size ▸ hG)
    change (circuitInputs C₀).card ≤ s * max 2 r + N + 1
    omega
  let e : U ≃ Fin U.card := (Fintype.equivFin U).trans (finCongr (Fintype.card_coe U))
  let ρ : Fin l → Fin l₀ := fun i =>
    if hi : i ∈ U then Fin.castLE hU_le (e ⟨i, hi⟩) else ⟨0, by omega⟩
  have hρ_inj : Function.Injective fun u : U => ρ u.1 := by
    intro u₁ u₂ heq
    simp only [ρ, u₁.2, u₂.2, ↓reduceDIte] at heq
    exact e.injective (Fin.castLE_injective hU_le heq)
  let C₁ : Circuit (fixedArityOracleSig r) l₀ N := C₀.mapInputs ρ
  have hC₁_size : C₁.size = G.size := rfl
  refine ⟨⟨⟨C₁.size, Nat.lt_succ_of_le (hC₁_size ▸ hG)⟩, C₁.program, C₁.outputs⟩, fun O => ?_⟩
  have hC₁_dist : (fixedArityToOracleCircuit r C₁).outputDist (fixedOracleInterp r O) =
      (Cslib.Probability.PMF.uniformOfFintype (BitString l₀)).map
        (C₁.eval (fixedArityInterp r O)) := by
    simp only [Circuit.outputDist]
    congr 1
    funext y
    exact eval_fixedArityToOracleCircuit r C₁ O y
  have hG_dist : G.outputDist (fixedOracleInterp r O) =
      (Cslib.Probability.PMF.uniformOfFintype (BitString l)).map
        (C₀.eval (fixedArityInterp r O)) := by
    simp only [Circuit.outputDist]
    congr 1
    funext x
    exact (eval_canonCircuit r G O x).symm
  change (fixedArityToOracleCircuit r C₁).outputDist (fixedOracleInterp r O) = _
  rw [hC₁_dist, hG_dist]
  let f : (U → Bool) → BitString N := fun u =>
    C₀.eval (fixedArityInterp r O) (fun i => if hi : i ∈ U then u ⟨i, hi⟩ else false)
  have hf_l : C₀.eval (fixedArityInterp r O) = fun x => f (fun u => x u.1) := by
    funext x
    refine eval_circuit_congr_inputs C₀ _ fun i hi => ?_
    have hiU : i ∈ U := hi
    simp [hiU]
  have hf_l₀ : C₁.eval (fixedArityInterp r O) = fun y => f (fun u => y (ρ u.1)) := by
    funext y
    rw [Circuit.eval_mapInputs]
    refine eval_circuit_congr_inputs C₀ _ fun i hi => ?_
    have hiU : i ∈ U := hi
    simp [hiU]
  rw [hf_l, hf_l₀]
  have h1 : (Cslib.Probability.PMF.uniformOfFintype (BitString l)).map
      (fun x => f (fun u => x u.1)) =
      (Cslib.Probability.PMF.uniformOfFintype (U → Bool)).map f := by
    change (Cslib.Probability.PMF.uniformOfFintype (Fin l → Bool)).map
      (f ∘ fun x (u : U) => x u.1) = _
    rw [← PMF.map_comp, uniform_map_comp_injective Subtype.val_injective]
  have h2 : (Cslib.Probability.PMF.uniformOfFintype (BitString l₀)).map
      (fun y => f (fun u => y (ρ u.1))) =
      (Cslib.Probability.PMF.uniformOfFintype (U → Bool)).map f := by
    change (Cslib.Probability.PMF.uniformOfFintype (Fin l₀ → Bool)).map
      (f ∘ fun y (u : U) => y (ρ u.1)) = _
    rw [← PMF.map_comp, uniform_map_comp_injective hρ_inj]
  rw [h1, h2]

@[instance_reducible]
private noncomputable def instFintypeLineFixed (r l k : ℕ) :
    Fintype (Line (fixedArityOracleSig r) l k) :=
  Fintype.ofEquiv _ (Line.equiv (fixedArityOracleSig r) l k).symm

@[instance_reducible]
private noncomputable def instFintypeProgramFixed (r l : ℕ) :
    (g : ℕ) → Fintype (Program (fixedArityOracleSig r) l g)
  | 0 => Fintype.ofEquiv _ (Program.emptyEquiv (fixedArityOracleSig r) l).symm
  | g + 1 =>
    let _ := instFintypeProgramFixed r l g
    let _ := instFintypeLineFixed r l g
    Fintype.ofEquiv _ (Program.gateEquiv (fixedArityOracleSig r) l g).symm

private theorem card_lineFixed_le (r l k : ℕ) :
    @Fintype.card (Line (fixedArityOracleSig r) l k) (instFintypeLineFixed r l k) ≤
      6 * (l + k + 1) ^ max 2 r := by
  let _ := instFintypeLineFixed r l k
  rw [Fintype.card_congr (Line.equiv (fixedArityOracleSig r) l k), Fintype.card_sigma]
  have hsum : ∀ op : Op ⊕ Unit,
      Fintype.card (Fin ((fixedArityOracleSig r).Arity op) → Wire l k) ≤
        (l + k + 1) ^ max 2 r := by
    intro op
    rw [Fintype.card_fun, Wire.card, Fintype.card_fin]
    have har := arity_fixedArityOracleSig_le r op
    calc (l + k) ^ (fixedArityOracleSig r).Arity op
        ≤ (l + k + 1) ^ (fixedArityOracleSig r).Arity op := Nat.pow_le_pow_left (by omega) _
      _ ≤ (l + k + 1) ^ max 2 r := Nat.pow_le_pow_right (by omega) har
  calc ∑ op : Op ⊕ Unit, Fintype.card (Fin ((fixedArityOracleSig r).Arity op) → Wire l k)
      ≤ ∑ _op : Op ⊕ Unit, (l + k + 1) ^ max 2 r := Finset.sum_le_sum fun op _ => hsum op
    _ = Fintype.card (Op ⊕ Unit) * (l + k + 1) ^ max 2 r := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = 6 * (l + k + 1) ^ max 2 r := by
        rw [Fintype.card_sum, Op.card, Fintype.card_unit]

private theorem card_programFixed_le (r l g : ℕ) :
    @Fintype.card (Program (fixedArityOracleSig r) l g) (instFintypeProgramFixed r l g) ≤
      (6 * (l + g + 1) ^ max 2 r) ^ g := by
  induction g with
  | zero =>
    let _ := instFintypeProgramFixed r l 0
    rw [Fintype.card_congr (Program.emptyEquiv (fixedArityOracleSig r) l), Fintype.card_punit,
      pow_zero]
  | succ g ih =>
    let _ := instFintypeProgramFixed r l (g + 1)
    let _ := instFintypeProgramFixed r l g
    let _ := instFintypeLineFixed r l g
    rw [Fintype.card_congr (Program.gateEquiv (fixedArityOracleSig r) l g), Fintype.card_prod,
      pow_succ]
    have h1 : Fintype.card (Program (fixedArityOracleSig r) l g) ≤
        (6 * (l + (g + 1) + 1) ^ max 2 r) ^ g :=
      ih.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) _)) g)
    have h2 : Fintype.card (Line (fixedArityOracleSig r) l g) ≤
        6 * (l + (g + 1) + 1) ^ max 2 r :=
      (card_lineFixed_le r l g).trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) _))
    exact Nat.mul_le_mul h1 h2

/-- Finite enumeration of `CanonCircuitSpace r s N`. -/
@[instance_reducible]
noncomputable def instFintypeCanonCircuitSpace (r s N : ℕ) :
    Fintype (CanonCircuitSpace r s N) :=
  let _ : ∀ g : Fin (s + 1), Fintype (Program (fixedArityOracleSig r)
      (s * max 2 r + N + 1) g.val) := fun g => instFintypeProgramFixed r _ g.val
  inferInstance

/-- Upper bound on the number of input-pruned fixed-arity oracle circuits of size at most `s`. -/
theorem card_canonCircuitSpace_le (r s N : ℕ) :
    @Fintype.card (CanonCircuitSpace r s N) (instFintypeCanonCircuitSpace r s N) ≤
      (s + 1) * (6 * (s * max 2 r + N + s + 2) ^ max 2 r) ^ s *
        (s * max 2 r + N + s + 2) ^ N := by
  let _ : ∀ g : Fin (s + 1),
      Fintype (Program (fixedArityOracleSig r) (s * max 2 r + N + 1) g.val) :=
    fun g => instFintypeProgramFixed r _ g.val
  let l₀ := s * max 2 r + N + 1
  change Fintype.card (Σ g : Fin (s + 1),
    Program (fixedArityOracleSig r) l₀ g.val × (Fin N → Wire l₀ g.val)) ≤ _
  rw [Fintype.card_sigma]
  have hterm : ∀ g : Fin (s + 1),
      @Fintype.card (Program (fixedArityOracleSig r) l₀ g.val × (Fin N → Wire l₀ g.val))
          (let _ := instFintypeProgramFixed r l₀ g.val; inferInstance) ≤
        (6 * (l₀ + s + 1) ^ max 2 r) ^ s * (l₀ + s + 1) ^ N := by
    intro g
    let _ := instFintypeProgramFixed r l₀ g.val
    rw [Fintype.card_prod, Fintype.card_fun, Wire.card, Fintype.card_fin]
    have hg : g.val ≤ s := Nat.le_of_lt_succ g.isLt
    have hp1 : Fintype.card (Program (fixedArityOracleSig r) l₀ g.val) ≤
        (6 * (l₀ + s + 1) ^ max 2 r) ^ s := by
      calc Fintype.card (Program (fixedArityOracleSig r) l₀ g.val)
          ≤ (6 * (l₀ + g.val + 1) ^ max 2 r) ^ g.val := card_programFixed_le r l₀ g.val
        _ ≤ (6 * (l₀ + s + 1) ^ max 2 r) ^ g.val :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) _)) _
        _ ≤ (6 * (l₀ + s + 1) ^ max 2 r) ^ s :=
            Nat.pow_le_pow_right (by positivity) hg
    have hp2 : (l₀ + g.val) ^ N ≤ (l₀ + s + 1) ^ N := Nat.pow_le_pow_left (by omega) N
    exact Nat.mul_le_mul hp1 hp2
  have hl0 : l₀ + s + 1 = s * max 2 r + N + s + 2 := by omega
  calc ∑ g : Fin (s + 1),
          @Fintype.card (Program (fixedArityOracleSig r) l₀ g.val × (Fin N → Wire l₀ g.val))
            (let _ := instFintypeProgramFixed r l₀ g.val; inferInstance)
      ≤ ∑ _g : Fin (s + 1), (6 * (l₀ + s + 1) ^ max 2 r) ^ s * (l₀ + s + 1) ^ N :=
        Finset.sum_le_sum fun g _ => hterm g
    _ = (s + 1) * ((6 * (l₀ + s + 1) ^ max 2 r) ^ s * (l₀ + s + 1) ^ N) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = (s + 1) * (6 * (s * max 2 r + N + s + 2) ^ max 2 r) ^ s *
          (s * max 2 r + N + s + 2) ^ N := by rw [hl0, mul_assoc]

end CanonicalCircuits

end Papers.arxiv_2510_03645
