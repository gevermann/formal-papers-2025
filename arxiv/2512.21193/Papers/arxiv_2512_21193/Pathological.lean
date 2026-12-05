module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brani Vidakovic, "Adjusted Kolmogorov
   Complexity of Binary Words with Empirical Entropy Normalization", arXiv:2512.21193 (v1),
   (https://arxiv.org/abs/2512.21193v1). Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21193.Defs
public import PaperLib.Computability.AlgorithmicRandomness.MeasureRandomness
public import PaperLib.Computability.AlgorithmicRandomness.Schnorr
public import PaperLib.InformationTheory.Entropy.BinomialTypes

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.KolmogorovComplexity.Kraft
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.RE

/-!
# Pathological Constrained 2-Block Measure Counterexample

Section 4.1 (`Non-ergodic and Pathological Measures`, `AKC6.tex`) of Vidakovic
(*Adjusted Kolmogorov Complexity of Binary Words with Empirical Entropy Normalization*,
`arXiv:2512.21193v1`), proved under standard Lean axioms: constrained 2-block measure
`pathologicalBlockMeasure`, admissible counts `(2n ↦ 3^n, 2n+1 ↦ 2 * 3^n)`, fourth-moment
block SLLN (`prefixProp ω → 1/2`, `prefixEntropy ω → 1`), and
`K(ω^m)/m = KA(ω^m)/m = R(ω^m) → (1/2) * log₂ 3 < 1`.
-/

public section

namespace Papers.arxiv_2512_21193

open Computability InformationTheory MeasureTheory
open scoped BigOperators ENNReal

section ConstrainedBlockMeasure

private lemma pathologicalBlockPMF_sum :
    (∑ p : Bool × Bool, if p = (true, false) then (0 : ℝ≥0∞) else (3 : ℝ≥0∞)⁻¹) = 1 := by
  suffices (3 : ℝ≥0∞)⁻¹ + ((3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹) = 1 by
    simpa [Fintype.sum_prod_type] using this
  rw [show (3 : ℝ≥0∞)⁻¹ + ((3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹) = 3 * 3⁻¹ by ring,
    ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top]

/-- Single-block PMF on `Bool × Bool`: uniform `1/3` on `{00, 01, 11}`, `0` on `(1, 0)`. -/
noncomputable def pathologicalBlockPMF : PMF (Bool × Bool) :=
  PMF.ofFintype (fun p : Bool × Bool ↦ if p = (true, false) then 0 else (3 : ℝ≥0∞)⁻¹)
    pathologicalBlockPMF_sum
/-- Definitional characterization of `pathologicalBlockPMF`. -/
lemma pathologicalBlockPMF_def : pathologicalBlockPMF =
    PMF.ofFintype (fun p : Bool × Bool ↦ if p = (true, false) then 0 else (3 : ℝ≥0∞)⁻¹) (by
      suffices (3 : ℝ≥0∞)⁻¹ + ((3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹) = 1 by
        simpa [Fintype.sum_prod_type] using this
      rw [show (3 : ℝ≥0∞)⁻¹ + ((3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹) = 3 * 3⁻¹ by ring,
        ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top]) := by rfl
/-- Pointwise evaluation of `pathologicalBlockPMF`. -/
@[simp] lemma pathologicalBlockPMF_apply (p : Bool × Bool) : pathologicalBlockPMF p =
    if p = (true, false) then 0 else (3 : ℝ≥0∞)⁻¹ := by
  rw [pathologicalBlockPMF_def, PMF.ofFintype_apply]
/-- Flattens an infinite sequence of bit pairs `ℕ → Bool × Bool` into `ℕ → Bool`. -/
def flattenPairs (f : ℕ → Bool × Bool) : ℕ → Bool :=
  fun n ↦ if n % 2 = 0 then (f (n / 2)).1 else (f (n / 2)).2
/-- Definitional characterization of `flattenPairs`. -/
lemma flattenPairs_def (f : ℕ → Bool × Bool) : flattenPairs f =
    fun n ↦ if n % 2 = 0 then (f (n / 2)).1 else (f (n / 2)).2 := by rfl
/-- Coordinatewise evaluation of `flattenPairs`. -/
@[simp] lemma flattenPairs_apply (f : ℕ → Bool × Bool) (n : ℕ) : flattenPairs f n =
    if n % 2 = 0 then (f (n / 2)).1 else (f (n / 2)).2 := by rfl
/-- Groups an infinite binary sequence into disjoint length-2 blocks `ℕ → Bool × Bool`. -/
def unflattenPairs (ω : ℕ → Bool) : ℕ → Bool × Bool := fun k ↦ (ω (2 * k), ω (2 * k + 1))
/-- Definitional characterization of `unflattenPairs`. -/
lemma unflattenPairs_def (ω : ℕ → Bool) :
    unflattenPairs ω = fun k ↦ (ω (2 * k), ω (2 * k + 1)) := by rfl
/-- Coordinatewise evaluation of `unflattenPairs`. -/
@[simp] lemma unflattenPairs_apply (ω : ℕ → Bool) (k : ℕ) :
    unflattenPairs ω k = (ω (2 * k), ω (2 * k + 1)) := by rfl
/-- Unflattening after flattening recovers the original pair sequence. -/
@[simp] lemma unflattenPairs_flattenPairs (f : ℕ → Bool × Bool) :
    unflattenPairs (flattenPairs f) = f := by
  ext k <;> simp [show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega,
    show (2 * k + 1) / 2 = k by omega]
/-- Flattening after unflattening recovers the original binary sequence. -/
@[simp] lemma flattenPairs_unflattenPairs (ω : ℕ → Bool) :
    flattenPairs (unflattenPairs ω) = ω := funext fun n ↦ by
  simp only [flattenPairs_apply, unflattenPairs_apply]; split_ifs <;> exact congrArg ω (by omega)
private lemma measurable_flattenPairs : Measurable flattenPairs := Measurable.of_eval fun n ↦ by
  by_cases h : n % 2 = 0 <;> simp only [flattenPairs_apply, h, ↓reduceIte]
  exacts [(measurable_pi_apply (n / 2)).fst, (measurable_pi_apply (n / 2)).snd]
private lemma measurable_unflattenPairs : Measurable unflattenPairs := Measurable.of_eval
  fun k ↦ (measurable_pi_apply (2 * k)).prodMk (measurable_pi_apply (2 * k + 1))
/-- Measurable equivalence between `ℕ → Bool × Bool` and `ℕ → Bool` via `flattenPairs`. -/
def measurableEquivFlattenPairs : (ℕ → Bool × Bool) ≃ᵐ (ℕ → Bool) where
  toFun := flattenPairs; invFun := unflattenPairs; left_inv := unflattenPairs_flattenPairs
  right_inv := flattenPairs_unflattenPairs; measurable_toFun := measurable_flattenPairs
  measurable_invFun := measurable_unflattenPairs
/-- Forward application of `measurableEquivFlattenPairs`. -/
@[simp] lemma measurableEquivFlattenPairs_apply (f : ℕ → Bool × Bool) :
    measurableEquivFlattenPairs f = flattenPairs f := by rfl
/-- Inverse application of `measurableEquivFlattenPairs`. -/
@[simp] lemma measurableEquivFlattenPairs_symm_apply (ω : ℕ → Bool) :
    measurableEquivFlattenPairs.symm ω = unflattenPairs ω := by rfl
private noncomputable def blockProdMeasure : Measure (ℕ → Bool × Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ pathologicalBlockPMF.toMeasure)
private instance instIsProbabilityMeasureBlockProdMeasure :
    IsProbabilityMeasure blockProdMeasure := by rw [blockProdMeasure]; infer_instance
private lemma blockProdMeasure_map_eval (k : ℕ) :
    blockProdMeasure.map (fun f : ℕ → Bool × Bool ↦ f k) = pathologicalBlockPMF.toMeasure := by
  rw [blockProdMeasure, Measure.infinitePi_map_eval]
/-- Constrained 2-block measure on `ℕ → Bool` emitting `{00, 01, 11}` uniformly (`10` has
probability `0`). -/
noncomputable def pathologicalBlockMeasure : Measure (ℕ → Bool) :=
  (Measure.infinitePi (fun _ : ℕ ↦ pathologicalBlockPMF.toMeasure)).map flattenPairs
/-- Definitional characterization of `pathologicalBlockMeasure`. -/
lemma pathologicalBlockMeasure_def : pathologicalBlockMeasure =
    (Measure.infinitePi (fun _ : ℕ ↦ pathologicalBlockPMF.toMeasure)).map flattenPairs := by rfl
/-- `pathologicalBlockMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasurePathologicalBlockMeasure :
    IsProbabilityMeasure pathologicalBlockMeasure := pathologicalBlockMeasure_def.symm ▸
  (Measure.isProbabilityMeasure_map_iff measurable_flattenPairs.aemeasurable).mpr inferInstance
private lemma pathologicalBlockMeasure_bad_block_eq_zero (k : ℕ) : pathologicalBlockMeasure
    {ω : ℕ → Bool | ω (2 * k) = true ∧ ω (2 * k + 1) = false} = 0 := by
  have hm : MeasurableSet {ω : ℕ → Bool | ω (2 * k) = true ∧ ω (2 * k + 1) = false} :=
    ((measurableSet_singleton _).preimage (measurable_pi_apply _)).inter
      ((measurableSet_singleton _).preimage (measurable_pi_apply _))
  rw [pathologicalBlockMeasure_def, Measure.map_apply measurable_flattenPairs hm,
    show flattenPairs ⁻¹' _ = (fun f : ℕ → Bool × Bool ↦ f k) ⁻¹' {(true, false)} from by
      ext f; simp [flattenPairs_apply, show (2 * k) % 2 = 0 by omega,
        show (2 * k) / 2 = k by omega, show (2 * k + 1) / 2 = k by omega, Prod.ext_iff],
    ← blockProdMeasure, ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton _),
    blockProdMeasure_map_eval, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp
private lemma blockProdMeasure_pi_range (n : ℕ) (g : Fin n → Bool × Bool)
    (hg : ∀ i : Fin n, g i ≠ (true, false)) : blockProdMeasure (Set.pi (Finset.range n : Set ℕ)
      (fun k ↦ if h : k < n then {g ⟨k, h⟩} else Set.univ)) = (3 : ℝ≥0∞)⁻¹ ^ n := by
  rw [blockProdMeasure, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete),
    Finset.prod_congr (g := fun _ ↦ (3 : ℝ≥0∞)⁻¹) rfl fun k hk ↦ by
      have hkn : k < n := Finset.mem_range.mp hk
      simp [hkn, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hg ⟨k, hkn⟩],
    Finset.prod_const, Finset.card_range]
/-- `pathologicalBlockMeasure` is not exchangeable: swapping coordinates `1` and `2` maps
a positive-measure event to the measure-`0` event `{ω | ω 0 = true ∧ ω 1 = false}`. -/
theorem not_exchangeableLaw_pathologicalBlockMeasure :
    ¬ TauCeti.Probability.ExchangeableLaw pathologicalBlockMeasure := by
  intro hex; let π := Equiv.swap 1 2; let A : Set (ℕ → Bool) := {ω | ω 0 = true ∧ ω 1 = false}
  have hA : MeasurableSet A := ((measurableSet_singleton _).preimage
    (measurable_pi_apply 0)).inter ((measurableSet_singleton _).preimage (measurable_pi_apply 1))
  have hmπ : Measurable (TauCeti.Probability.permReindex (α := Bool) π) := Measurable.of_eval
    fun k ↦ by simp_rw [TauCeti.Probability.permReindex_apply]; exact measurable_pi_apply (π k)
  have hle : (3 : ℝ≥0∞)⁻¹ ^ 2 ≤ pathologicalBlockMeasure A := by
    let g : Fin 2 → Bool × Bool := fun i ↦ if i.1 = 0 then (true, true) else (false, false)
    rw [← blockProdMeasure_pi_range 2 g (fun i ↦ by fin_cases i <;> simp [g]),
      ← hex.map_permReindex π, Measure.map_apply hmπ hA, pathologicalBlockMeasure_def,
      Measure.map_apply measurable_flattenPairs (hmπ hA)]
    exact measure_mono fun f hf ↦ by simp [A, TauCeti.Probability.permReindex_apply,
      show π 0 = 0 by decide, show π 1 = 2 by decide,
      (by simpa [g] using hf 0 (by simp) : f 0 = (true, true)),
      (by simpa [g] using hf 1 (by simp) : f 1 = (false, false))]
  rw [pathologicalBlockMeasure_bad_block_eq_zero 0, nonpos_iff_eq_zero] at hle; simp at hle
/-- Existence of a Martin-Löf random sequence with respect to `pathologicalBlockMeasure`. -/
theorem exists_isMartinLofRandomFor_pathologicalBlockMeasure :
    ∃ ω : ℕ → Bool, IsMartinLofRandomFor pathologicalBlockMeasure ω :=
  Computability.exists_isMartinLofRandomFor pathologicalBlockMeasure

end ConstrainedBlockMeasure

section AdmissibleWords

/-- A binary word `w` is admissible iff no aligned 2-block `(w[2k], w[2k+1])` is `(1, 0)`. -/
def IsAdmissiblePrefix (w : List Bool) : Prop :=
  ∀ k : ℕ, 2 * k + 1 < w.length → ¬ (w[2 * k]! = true ∧ w[2 * k + 1]! = false)
/-- Definitional characterization of `IsAdmissiblePrefix`. -/
lemma isAdmissiblePrefix_def (w : List Bool) : IsAdmissiblePrefix w =
    ∀ k : ℕ, 2 * k + 1 < w.length → ¬ (w[2 * k]! = true ∧ w[2 * k + 1]! = false) := by rfl
/-- Logical characterization of `IsAdmissiblePrefix`. -/
lemma isAdmissiblePrefix_iff {w : List Bool} : IsAdmissiblePrefix w ↔
    ∀ k : ℕ, 2 * k + 1 < w.length → ¬ (w[2 * k]! = true ∧ w[2 * k + 1]! = false) := by rfl
/-- Computable boolean predicate checking admissibility of aligned 2-blocks in `w`. -/
def isAdmissiblePrefixBool : List Bool → Bool
  | [] | [_] => true
  | a :: b :: rest => (!(a && !b)) && isAdmissiblePrefixBool rest
/-- `isAdmissiblePrefixBool` on `[]` is `true`. -/
@[simp] lemma isAdmissiblePrefixBool_nil : isAdmissiblePrefixBool [] = true := by rfl
/-- `isAdmissiblePrefixBool` on `[b]` is `true`. -/
@[simp] lemma isAdmissiblePrefixBool_singleton (b : Bool) :
    isAdmissiblePrefixBool [b] = true := by rfl
/-- Recursive step of `isAdmissiblePrefixBool` on `a :: b :: rest`. -/
@[simp] lemma isAdmissiblePrefixBool_cons_cons (a b : Bool) (rest : List Bool) :
    isAdmissiblePrefixBool (a :: b :: rest) = ((!(a && !b)) && isAdmissiblePrefixBool rest) := by
  rfl
private lemma isAdmissiblePrefix_cons_cons_iff {a b : Bool} {rest : List Bool} :
    IsAdmissiblePrefix (a :: b :: rest) ↔ ¬ (a = true ∧ b = false) ∧ IsAdmissiblePrefix rest := by
  rw [isAdmissiblePrefix_iff, isAdmissiblePrefix_iff]
  refine ⟨fun h ↦ ⟨by simpa using h 0 (by simp), fun k hk ↦ by
      simpa [Nat.mul_add, Nat.add_assoc] using h (k + 1) (by simp; omega)⟩,
    fun ⟨hab, hrest⟩ k hk ↦ by cases k with | zero => simpa using hab | succ k =>
      simpa [Nat.mul_add, Nat.add_assoc] using hrest k (by simp at hk; omega)⟩
/-- `isAdmissiblePrefixBool w = true` iff `IsAdmissiblePrefix w`. -/
theorem isAdmissiblePrefixBool_eq_true_iff (w : List Bool) :
    isAdmissiblePrefixBool w = true ↔ IsAdmissiblePrefix w := by
  match w with
  | [] | [_] => simp [isAdmissiblePrefix_iff]
  | a :: b :: rest =>
    rw [isAdmissiblePrefixBool_cons_cons, Bool.and_eq_true,
      isAdmissiblePrefixBool_eq_true_iff rest, isAdmissiblePrefix_cons_cons_iff]
    cases a <;> cases b <;> simp
private def admFoldStep (s : Bool × Option Bool) (b : Bool) : Bool × Option Bool :=
  match s.2 with | none => (s.1, some b) | some a => (s.1 && !(a && !b), none)
private lemma primrec_admFoldStep : Primrec₂ admFoldStep :=
  (Primrec.option_casesOn (Primrec.snd.comp Primrec.fst)
    ((Primrec.fst.comp Primrec.fst).pair (Primrec.option_some.comp Primrec.snd))
    (((Primrec.and.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.not.comp
      (Primrec.and.comp Primrec.snd (Primrec.not.comp (Primrec.snd.comp Primrec.fst))))).pair
      (Primrec.const none)).to₂)).to₂.of_eq fun ⟨_, oa⟩ _ ↦ by cases oa <;> rfl
private lemma foldl_admFoldStep (w : List Bool) (ok : Bool) :
    (w.foldl admFoldStep (ok, none)).1 = (ok && isAdmissiblePrefixBool w) := by
  match w with
  | [] => simp | [b] => simp [admFoldStep]
  | a :: b :: rest => simp [admFoldStep, foldl_admFoldStep rest, Bool.and_assoc]
/-- `isAdmissiblePrefixBool` is primitive recursive. -/
theorem primrec_isAdmissiblePrefixBool : Primrec isAdmissiblePrefixBool :=
  (Primrec.fst.comp (Primrec.list_foldl Primrec.id (Primrec.const (true, none))
    (Primrec.comp (primrec_admFoldStep : Primrec _) Primrec.snd).to₂)).of_eq fun w ↦ by
      simpa using foldl_admFoldStep w true
/-- Finite set of admissible binary words of length `m`. -/
def admissibleWords (m : ℕ) : Finset (List Bool) :=
  (stringsOfLength m).filter (fun w ↦ isAdmissiblePrefixBool w = true)
/-- Definitional characterization of `admissibleWords`. -/
lemma admissibleWords_def (m : ℕ) : admissibleWords m =
    (stringsOfLength m).filter (fun w ↦ isAdmissiblePrefixBool w = true) := by rfl
/-- Membership characterization for `admissibleWords m`. -/
@[simp] lemma mem_admissibleWords_iff {m : ℕ} {w : List Bool} :
    w ∈ admissibleWords m ↔ w.length = m ∧ IsAdmissiblePrefix w := by
  rw [admissibleWords_def, Finset.mem_filter, mem_stringsOfLength,
    isAdmissiblePrefixBool_eq_true_iff]
private def admList (m : ℕ) : List (List Bool) := (wordsOfLength m).filter isAdmissiblePrefixBool
private lemma mem_admList_iff {m w} : w ∈ admList m ↔ w ∈ admissibleWords m := by
  simp [admList, admissibleWords_def, mem_wordsOfLength, mem_stringsOfLength]
private lemma length_admList (m : ℕ) : (admList m).length = (admissibleWords m).card :=
  (List.toFinset_card_of_nodup ((nodup_wordsOfLength m).filter _)).symm.trans (congr_arg
    Finset.card (by ext w; simp [isAdmissiblePrefixBool_eq_true_iff]))
private lemma primrec_admList : Primrec admList := ((Primrec.listFilter (Primrec.eq.comp
  primrec_isAdmissiblePrefixBool (Primrec.const true))).comp primrec_wordsOfLength).of_eq fun m ↦
    List.filter_congr fun w _ ↦ by cases isAdmissiblePrefixBool w <;> simp
private lemma card_admissibleWords_add_two (m : ℕ) :
    (admissibleWords (m + 2)).card = 3 * (admissibleWords m).card := by
  let S : Finset (Bool × Bool) := {(false, false), (false, true), (true, true)}
  have himg : admissibleWords (m + 2) =
      (S ×ˢ admissibleWords m).image (fun x ↦ x.1.1 :: x.1.2 :: x.2) := by
    ext w; simp only [Finset.mem_image, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, mem_admissibleWords_iff, Prod.exists, S]
    refine ⟨fun ⟨hl, ha⟩ ↦ ?_, fun ⟨a, b, r, ⟨hab, hr, ha⟩, h⟩ ↦ ?_⟩
    · rcases w with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> try (simp at hl; done)
      rw [isAdmissiblePrefix_cons_cons_iff] at ha
      refine ⟨a, b, r, ⟨?_, by simp_all, ha.2⟩, rfl⟩; cases a <;> cases b <;> simp_all
    · subst h; refine ⟨by simp [hr], isAdmissiblePrefix_cons_cons_iff.mpr ⟨?_, ha⟩⟩
      cases a <;> cases b <;> simp_all
  rw [himg, Finset.card_image_of_injective _ (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by
    simp only [List.cons.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl),
    Finset.card_product, show S.card = 3 by decide]
/-- At even length `2 * n`, there are exactly `3 ^ n` admissible words. -/
theorem card_admissibleWords_two_mul (n : ℕ) : (admissibleWords (2 * n)).card = 3 ^ n := by
  induction n with
  | zero =>
    suffices admissibleWords 0 = {[]} by simp [this]
    ext w
    simp only [mem_admissibleWords_iff, List.length_eq_zero_iff, Finset.mem_singleton,
      and_iff_left_iff_imp]
    rintro rfl _ hk; simp at hk
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, card_admissibleWords_add_two, ih, pow_succ']
/-- At odd length `2 * n + 1`, there are exactly `2 * 3 ^ n` admissible words. -/
theorem card_admissibleWords_two_mul_add_one (n : ℕ) :
    (admissibleWords (2 * n + 1)).card = 2 * 3 ^ n := by
  induction n with
  | zero =>
    suffices admissibleWords 1 = {[false], [true]} by simp [this]
    ext w; simp only [mem_admissibleWords_iff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hl, _⟩ ↦ by rcases w with _ | ⟨b, _ | _⟩ <;> simp at hl; cases b <;> simp,
      fun h ↦ by rcases h with rfl | rfl <;> exact ⟨rfl, fun _ hk ↦ by simp at hk⟩⟩
  | succ n ih => rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
    card_admissibleWords_add_two, ih, pow_succ']; ring
/-- Upper bound `(admissibleWords m).card ≤ 2 * 3 ^ (m / 2)` for all `m : ℕ`. -/
theorem card_admissibleWords_le (m : ℕ) :
    ((admissibleWords m).card : ℝ) ≤ 2 * (3 : ℝ) ^ ((m : ℝ) / 2) := by
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · rw [card_admissibleWords_two_mul]; push_cast
    rw [show (2 * (n : ℝ)) / 2 = (n : ℝ) by ring, Real.rpow_natCast]
    linarith [show (0 : ℝ) ≤ (3 : ℝ) ^ n by positivity]
  · rw [card_admissibleWords_two_mul_add_one]; push_cast; rw [← Real.rpow_natCast (3 : ℝ) n]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith)) (by positivity)
/-- Every `pathologicalBlockMeasure`-Martin-Löf random sequence has all prefixes admissible. -/
theorem admissible_of_isMartinLofRandomFor {ω : ℕ → Bool}
    (hω : IsMartinLofRandomFor pathologicalBlockMeasure ω) (m : ℕ) :
    prefixWord ω m ∈ admissibleWords m := by
  let V : ℕ → Set (ℕ → Bool) := fun _ ↦
    ⋃ (w : List Bool) (_ : isAdmissiblePrefixBool w = false), PiNat.wordCylinder w
  have hV0 (n : ℕ) : pathologicalBlockMeasure (V n) = 0 := by
    rw [show V n = ⋃ w ∈ {w | isAdmissiblePrefixBool w = false}, PiNat.wordCylinder w by rfl,
      measure_biUnion_null_iff (Set.to_countable _)]
    intro w hw
    have hn : ¬ IsAdmissiblePrefix w := by rw [← isAdmissiblePrefixBool_eq_true_iff, hw]; decide
    rw [isAdmissiblePrefix_iff] at hn; push Not at hn; obtain ⟨k, hk, h1, h0⟩ := hn
    exact measure_mono_null (t := {ξ : ℕ → Bool | ξ (2 * k) = true ∧ ξ (2 * k + 1) = false})
      (fun ξ hξ ↦ ⟨(PiNat.mem_wordCylinder_iff.mp hξ _ (by omega)).trans
        (getElem!_pos w (2 * k) (by omega) ▸ h1), (PiNat.mem_wordCylinder_iff.mp hξ _
          (by omega)).trans (getElem!_pos w (2 * k + 1) (by omega) ▸ h0)⟩)
      (pathologicalBlockMeasure_bad_block_eq_zero k)
  rw [mem_admissibleWords_iff, length_prefixWord, ← isAdmissiblePrefixBool_eq_true_iff]
  refine ⟨rfl, ?_⟩; by_contra hfb
  exact (isMartinLofRandomFor_iff.mp hω) V (isMartinLofTestFor_iff.mpr
    ⟨isUniformCEOpenSeq_iff.mpr ⟨_, ((Primrec.eq.comp (primrec_isAdmissiblePrefixBool.comp
      Primrec.snd) (Primrec.const false)).computablePred).to_re, fun _ ↦ rfl⟩,
      fun n ↦ (hV0 n).trans_le bot_le⟩) (Set.mem_iInter.mpr fun _ ↦ Set.mem_iUnion₂.mpr
    ⟨prefixWord ω m, Bool.eq_false_iff.mpr hfb, prefixWord_self_mem_wordCylinder ω m⟩)

end AdmissibleWords

section MeasureAndSLLN

private lemma isAdmissiblePrefix_take_even {w : List Bool} (hw : IsAdmissiblePrefix w) (n : ℕ)
    (hn : 2 * n ≤ w.length) : IsAdmissiblePrefix (w.take (2 * n)) := by
  rw [isAdmissiblePrefix_iff] at hw ⊢; intro k hk
  have hlen : (w.take (2 * n)).length = 2 * n := List.length_take_of_le hn
  rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), List.getElem_take,
    List.getElem_take, ← getElem!_pos w _ (by omega),
    ← getElem!_pos w _ (by omega)]; exact hw k (by omega)
/-- Exact `pathologicalBlockMeasure` of an even-length admissible word cylinder. -/
theorem pathologicalBlockMeasure_wordCylinder_two_mul {n : ℕ} {x : List Bool}
    (hx : x ∈ admissibleWords (2 * n)) :
    pathologicalBlockMeasure (PiNat.wordCylinder x) = (3 : ℝ≥0∞)⁻¹ ^ n := by
  obtain ⟨hlen, hadm⟩ := mem_admissibleWords_iff.mp hx
  let g : Fin n → Bool × Bool := fun k ↦ (x[2 * k.1]'(by omega), x[2 * k.1 + 1]'(by omega))
  have hg : ∀ k : Fin n, g k ≠ (true, false) := fun k h ↦ (isAdmissiblePrefix_iff.mp hadm)
    k.1 (by omega) ⟨(getElem!_pos x (2 * k.1) (by omega)).trans (congr_arg Prod.fst h),
      (getElem!_pos x (2 * k.1 + 1) (by omega)).trans (congr_arg Prod.snd h)⟩
  have hpre : flattenPairs ⁻¹' PiNat.wordCylinder x = Set.pi (Finset.range n : Set ℕ)
      (fun k ↦ if h : k < n then {g ⟨k, h⟩} else Set.univ) := by
    ext f; simp only [Set.mem_preimage, PiNat.mem_wordCylinder_iff, Set.mem_pi, Finset.mem_coe,
      Finset.mem_range, flattenPairs_apply]
    refine ⟨fun hf k hk ↦ ?_, fun hf i hi ↦ ?_⟩
    · have h0 := hf (2 * k) (by omega); have h1 := hf (2 * k + 1) (by omega)
      simp only [hk, ↓reduceDIte, g, Set.mem_singleton_iff, show (2 * k) % 2 = 0 by omega,
        show (2 * k) / 2 = k by omega, show ¬ (2 * k + 1) % 2 = 0 by omega,
        show (2 * k + 1) / 2 = k by omega, ↓reduceIte] at h0 h1 ⊢; exact Prod.ext h0 h1
    · have hfk : f (i / 2) = g ⟨i / 2, by omega⟩ := by
        simpa [show i / 2 < n by omega] using hf (i / 2) (by omega)
      by_cases him : i % 2 = 0
      · simp only [him, ↓reduceIte, congr_arg Prod.fst hfk, g, show 2 * (i / 2) = i by omega]
      · simp only [him, ↓reduceIte, congr_arg Prod.snd hfk, g, show 2 * (i / 2) + 1 = i by omega]
  rw [pathologicalBlockMeasure_def, Measure.map_apply measurable_flattenPairs
    (PiNat.measurableSet_wordCylinder x), hpre]
  exact blockProdMeasure_pi_range n g hg
/-- Upper bound on `pathologicalBlockMeasure (PiNat.wordCylinder x)` on `admissibleWords m`. -/
theorem pathologicalBlockMeasure_wordCylinder_le {m : ℕ} {x : List Bool}
    (hx : x ∈ admissibleWords m) :
    pathologicalBlockMeasure (PiNat.wordCylinder x) ≤ ENNReal.ofReal ((3 : ℝ)⁻¹ ^ (m / 2)) := by
  obtain ⟨hlen, hadm⟩ := mem_admissibleWords_iff.mp hx
  refine (measure_mono (List.take_prefix (2 * (m / 2)) x).wordCylinder_subset).trans_eq ?_
  rw [pathologicalBlockMeasure_wordCylinder_two_mul (n := m / 2) (mem_admissibleWords_iff.mpr
    ⟨by simp [List.length_take, Nat.min_eq_left (by omega : 2 * (m / 2) ≤ x.length)],
      isAdmissiblePrefix_take_even hadm _ (by omega)⟩), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private def blockCenteredRV (p : Bool × Bool) : ℝ :=
  ((if p.1 then (1 : ℝ) else 0) + (if p.2 then (1 : ℝ) else 0)) - 1
private lemma abs_blockCenteredRV_le_one (p : Bool × Bool) : |blockCenteredRV p| ≤ 1 := by
  rcases p with ⟨_ | _, _ | _⟩ <;> simp [blockCenteredRV]
private lemma integrable_block_of_abs_le {f : (ℕ → Bool × Bool) → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ X, |f X| ≤ C) : Integrable f blockProdMeasure :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun X ↦ by simpa [Real.norm_eq_abs] using hC X)
private lemma integral_block_sum_fourth_le (n : ℕ) :
    ∫ f, (∑ k ∈ Finset.range n, blockCenteredRV (f k)) ^ 4 ∂blockProdMeasure ≤
      3 * (n : ℝ) ^ 2 := by
  let Y : ℕ → (ℕ → Bool × Bool) → ℝ := fun k f ↦ blockCenteredRV (f k)
  let S : ℕ → (ℕ → Bool × Bool) → ℝ := fun m f ↦ ∑ k ∈ Finset.range m, Y k f
  have hYm (k : ℕ) : Measurable (Y k) :=
    (Measurable.of_discrete (f := blockCenteredRV)).comp (measurable_pi_apply k)
  have hSm (m : ℕ) : Measurable (S m) := Finset.measurable_sum _ fun k _ ↦ hYm k
  have hI (m a b : ℕ) : Integrable (fun f ↦ S m f ^ a * Y m f ^ b) blockProdMeasure := by
    refine integrable_block_of_abs_le (((hSm m).pow_const a).mul ((hYm m).pow_const b))
      ((m : ℝ) ^ a) fun f ↦ ?_
    have hS_le : |S m f| ≤ (m : ℝ) := (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun k _ ↦ abs_blockCenteredRV_le_one (f k)).trans (by simp)
    simpa [abs_mul, abs_pow] using mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hS_le a)
      (pow_le_one₀ (abs_nonneg _) (abs_blockCenteredRV_le_one (f m)))
      (by positivity) (by positivity)
  have hSi (m k : ℕ) : Integrable (fun f ↦ S m f ^ k) blockProdMeasure := by simpa using hI m k 0
  have hYi (m k : ℕ) : Integrable (fun f ↦ Y m f ^ k) blockProdMeasure := by simpa using hI m 0 k
  have hInd : ProbabilityTheory.iIndepFun Y blockProdMeasure := by
    rw [blockProdMeasure]; exact ProbabilityTheory.iIndepFun_infinitePi
      (X := fun _ p ↦ blockCenteredRV p) fun _ ↦ Measurable.of_discrete
  have hSY (m : ℕ) : ProbabilityTheory.IndepFun (S m) (Y m) blockProdMeasure :=
    (show (∑ j ∈ Finset.range m, Y j) = S m from funext fun f ↦ Finset.sum_apply f _ _) ▸
      hInd.indepFun_sum_range_succ hYm m
  have hEY (m : ℕ) : ∫ f, Y m f ∂blockProdMeasure = 0 := by
    rw [show ∫ f, Y m f ∂blockProdMeasure = ∫ p, blockCenteredRV p ∂pathologicalBlockPMF.toMeasure
      from by rw [← blockProdMeasure_map_eval m, integral_map (measurable_pi_apply m).aemeasurable
        AEStronglyMeasurable.of_discrete], integral_fintype Integrable.of_finite]
    simp [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      Fintype.sum_prod_type, blockCenteredRV]
  have hES (m : ℕ) : ∫ f, S m f ∂blockProdMeasure = 0 := by
    simp [S, integral_finsetSum _ fun k _ ↦ by simpa using hYi k 1, hEY]
  have hP (m a b : ℕ) : ∫ f, S m f ^ a * Y m f ^ b ∂blockProdMeasure =
      (∫ f, S m f ^ a ∂blockProdMeasure) * (∫ f, Y m f ^ b ∂blockProdMeasure) :=
    ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral ((hSY m).comp
      (measurable_id.pow_const a) (measurable_id.pow_const b))
      ((hSm m).pow_const a).aestronglyMeasurable ((hYm m).pow_const b).aestronglyMeasurable
  have hadd : ∀ {f g : (ℕ → Bool × Bool) → ℝ}, Integrable f blockProdMeasure →
      Integrable g blockProdMeasure → Integrable (fun X ↦ f X + g X) blockProdMeasure :=
    fun hf hg ↦ hf.add hg
  have h0 (m a b : ℕ) (h : a = 1 ∨ b = 1) (c : ℝ) :
      ∫ f, c * (S m f ^ a * Y m f ^ b) ∂blockProdMeasure = 0 := by
    rw [integral_const_mul]; rcases h with rfl | rfl <;> rw [hP] <;> simp [pow_one, hES m, hEY m]
  have hYl (m k : ℕ) : ∫ f, Y m f ^ k ∂blockProdMeasure ≤ 1 := by
    refine (integral_mono (hYi m k) (integrable_const 1) fun f ↦
      (le_abs_self _).trans ?_).trans_eq (by simp)
    simpa [abs_pow] using pow_le_one₀ (abs_nonneg _) (abs_blockCenteredRV_le_one (f m))
  have hS2 (m : ℕ) : ∫ f, S m f ^ 2 ∂blockProdMeasure ≤ (m : ℝ) := by
    induction m with | zero => simp [S] | succ m ih =>
      simp_rw [show ∀ f, S (m + 1) f ^ 2 = (S m f ^ 2 + 2 * (S m f ^ 1 * Y m f ^ 1)) +
        Y m f ^ 2 from fun f ↦ by simp only [S, Finset.sum_range_succ]; ring]
      rw [integral_add (hadd (hSi m 2) ((hI m 1 1).const_mul 2)) (hYi m 2), integral_add
        (hSi m 2) ((hI m 1 1).const_mul 2), h0 m 1 1 (Or.inl rfl) 2, add_zero]
      push_cast; linarith [hYl m 2]
  have hS4 (m : ℕ) : ∫ f, S m f ^ 4 ∂blockProdMeasure ≤ 3 * (m : ℝ) ^ 2 := by
    induction m with | zero => simp [S] | succ m ih =>
      have hA := hadd (hSi m 4) ((hI m 3 1).const_mul 4)
      have hB := hadd hA ((hI m 2 2).const_mul 6)
      simp_rw [show ∀ f, S (m + 1) f ^ 4 = (((S m f ^ 4 + 4 * (S m f ^ 3 * Y m f ^ 1)) + 6 *
        (S m f ^ 2 * Y m f ^ 2)) + 4 * (S m f ^ 1 * Y m f ^ 3)) + Y m f ^ 4 from fun f ↦ by
        simp only [S, Finset.sum_range_succ]; ring]
      rw [integral_add (hadd hB ((hI m 1 3).const_mul 4)) (hYi m 4), integral_add hB
        ((hI m 1 3).const_mul 4), integral_add hA ((hI m 2 2).const_mul 6), integral_add
        (hSi m 4) ((hI m 3 1).const_mul 4), h0 m 3 1 (Or.inr rfl) 4, add_zero, h0 m 1 3
        (Or.inl rfl) 4, add_zero, integral_const_mul (μ := blockProdMeasure) 6
        (fun f ↦ S m f ^ 2 * Y m f ^ 2), hP m 2 2]
      push_cast; nlinarith [hYl m 4, mul_le_mul (hS2 m) (hYl m 2)
        (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)]
  simpa [S, Y] using hS4 n
private lemma count_true_prefixWord_two_mul (f : ℕ → Bool × Bool) (n : ℕ) :
    ((prefixWord (flattenPairs f) (2 * n)).count true : ℝ) - n =
      ∑ k ∈ Finset.range n, blockCenteredRV (f k) := by
  induction n with | zero => simp [prefixWord_zero] | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, prefixWord_succ, prefixWord_succ,
      List.count_append, List.count_append, Finset.sum_range_succ, ← ih]
    simp only [flattenPairs_apply, blockCenteredRV, show (2 * n) % 2 = 0 by omega,
      show ¬ (2 * n + 1) % 2 = 0 by omega, show (2 * n) / 2 = n by omega,
      show (2 * n + 1) / 2 = n by omega, ↓reduceIte, List.count_singleton]
    rcases f n with ⟨_ | _, _ | _⟩ <;> simp <;> ring
private lemma abs_count_true_sub_half_le (ω : ℕ → Bool) (m : ℕ) :
    |((prefixWord ω m).count true : ℝ) - (m : ℝ) / 2| ≤
      |∑ k ∈ Finset.range (m / 2), blockCenteredRV (unflattenPairs ω k)| + 1 := by
  let f := unflattenPairs ω; have hωf : flattenPairs f = ω := flattenPairs_unflattenPairs ω
  rcases Nat.even_or_odd' m with ⟨n, hm | hm⟩ <;> have hn : m / 2 = n := by omega
  · rw [hn, ← hωf, hm, unflattenPairs_flattenPairs, show ((2 * n : ℕ) : ℝ) / 2 = (n : ℝ) by
      push_cast; ring, count_true_prefixWord_two_mul]; linarith
  · rw [hn, hm, ← hωf, unflattenPairs_flattenPairs, prefixWord_succ, List.count_append,
      show (((prefixWord (flattenPairs f) (2 * n)).count true + [(flattenPairs f) (2 * n)].count
        true : ℕ) : ℝ) - ((2 * n + 1 : ℕ) : ℝ) / 2 = (((prefixWord (flattenPairs f) (2 * n)).count
        true : ℝ) - n) + ((([(flattenPairs f) (2 * n)].count true : ℕ) : ℝ) - 1 / 2) by
        push_cast; ring, count_true_prefixWord_two_mul]
    exact (abs_add_le _ _).trans
      (add_le_add le_rfl (by cases (flattenPairs f) (2 * n) <;> simp <;> norm_num))
private lemma pathologicalBlockMeasure_abs_freq_sub_half_ge_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → pathologicalBlockMeasure
      {ω : ℕ → Bool | δ ≤ |((prefixWord ω m).count true : ℝ) / m - 1 / 2|} ≤
        ENNReal.ofReal ((C : ℝ) / (m : ℝ) ^ 2) := by
  let N₀ := Nat.ceil (2 / δ) + 1
  obtain ⟨C, hC⟩ := exists_rat_gt (max (48 / δ ^ 4) ((N₀ : ℝ) ^ 2))
  refine ⟨C, Rat.cast_nonneg.mp (le_trans (by positivity) ((le_max_right _ _).trans hC.le)),
    fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; by_cases hmN : m < N₀
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr ((one_le_div (by positivity)).mpr
      ((pow_le_pow_left₀ hm_pos.le (by exact_mod_cast hmN.le) 2).trans
        ((le_max_right _ _).trans hC.le))))
  · have hN : 2 / δ ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 / δ) ≤ m))
    let S : (ℕ → Bool × Bool) → ℝ := fun f ↦ ∑ k ∈ Finset.range (m / 2), blockCenteredRV (f k)
    have hSm : Measurable S := Finset.measurable_sum _ fun k _ ↦
      (Measurable.of_discrete (f := blockCenteredRV)).comp (measurable_pi_apply k)
    have hint4 : Integrable (fun f ↦ S f ^ 4) blockProdMeasure :=
      integrable_block_of_abs_le (hSm.pow_const 4) (((m / 2 : ℕ) : ℝ) ^ 4) fun f ↦ by
        simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _
          ).trans <| (Finset.sum_le_sum fun k _ ↦ abs_blockCenteredRV_le_one (f k)).trans
            (by simp) : |S f| ≤ ((m / 2 : ℕ) : ℝ)) 4
    have hsub : {ω : ℕ → Bool | δ ≤ |((prefixWord ω m).count true : ℝ) / m - 1 / 2|} ⊆
        unflattenPairs ⁻¹' {f : ℕ → Bool × Bool | ((m : ℝ) * (δ / 2)) ^ 4 ≤ S f ^ 4} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hω ⊢
      have h1 : δ * (m : ℝ) ≤ |((prefixWord ω m).count true : ℝ) - (m : ℝ) / 2| := by
        rw [show ((prefixWord ω m).count true : ℝ) / m - 1 / 2 =
          (((prefixWord ω m).count true : ℝ) - (m : ℝ) / 2) / m by field_simp [hm_pos.ne'],
          abs_div, abs_of_pos hm_pos, le_div_iff₀ hm_pos] at hω; exact hω
      have h3 : (1 : ℝ) ≤ (m : ℝ) * (δ / 2) :=
        (div_le_iff₀ (by positivity : (0 : ℝ) < δ / 2)).mp (by simpa [div_div] using hN)
      have h2 : (m : ℝ) * (δ / 2) ≤ |S (unflattenPairs ω)| := by
        linarith [h1.trans (abs_count_true_sub_half_le ω m)]
      exact (pow_le_pow_left₀ (by positivity) h2 4).trans_eq
        (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs])
    have hreal : blockProdMeasure.real {f | ((m : ℝ) * (δ / 2)) ^ 4 ≤ S f ^ 4} ≤
        (C : ℝ) / (m : ℝ) ^ 2 := by
      refine ((le_div_iff₀' (by positivity)).mpr ((mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun f ↦ by positivity :
          (0 : (ℕ → Bool × Bool) → ℝ) ≤ᵐ[blockProdMeasure] fun f ↦ S f ^ 4)
        hint4 (((m : ℝ) * (δ / 2)) ^ 4)).trans (integral_block_sum_fourth_le (m / 2)))).trans
        ((div_le_div_of_nonneg_right (by gcongr; exact_mod_cast Nat.div_le_self m 2 :
          3 * ((m / 2 : ℕ) : ℝ) ^ 2 ≤ 3 * (m : ℝ) ^ 2) (by positivity)).trans ?_)
      rw [show 3 * (m : ℝ) ^ 2 / ((m : ℝ) * (δ / 2)) ^ 4 = (48 / δ ^ 4) / (m : ℝ) ^ 2 by
        field_simp [hm_pos.ne', hδ.ne']; ring]
      exact div_le_div_of_nonneg_right ((le_max_left _ _).trans hC.le) (by positivity)
    refine (measure_mono hsub).trans ?_
    rw [pathologicalBlockMeasure_def, Measure.map_apply measurable_flattenPairs ((measurableSet_le
      measurable_const (hSm.pow_const 4)).preimage measurable_unflattenPairs),
      show flattenPairs ⁻¹' (unflattenPairs ⁻¹' _) = {f | ((m : ℝ) * (δ / 2)) ^ 4 ≤ S f ^ 4}
        by ext f; simp, ← blockProdMeasure, ← ofReal_measureReal (μ := blockProdMeasure)]
    exact ENNReal.ofReal_le_ofReal hreal
private lemma tsum_ofReal_div_sq_le (C : ℝ) (hC : 0 ≤ C) (n : ℕ) :
    (∑' k : ℕ, ENNReal.ofReal (C / ((n + 2 + k : ℕ) : ℝ) ^ 2)) ≤
      ENNReal.ofReal (C / ((n + 1 : ℕ) : ℝ)) := by
  rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun N ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_; simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
    (Finset.sum_range_sub' (fun k ↦ ((n + 1 + k : ℕ) : ℝ)⁻¹) N)).trans
    (sub_le_self _ (by positivity))) hC
  rw [show ((n + 1 + (k + 1) : ℕ) : ℝ) = ((n + 2 + k : ℕ) : ℝ) by push_cast; ring, ← one_div,
    ← one_div, ← one_div, div_sub_div _ _ (by positivity) (by positivity),
    show 1 * ((n + 2 + k : ℕ) : ℝ) - ((n + 1 + k : ℕ) : ℝ) * 1 = 1 by push_cast; ring, sq]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (by omega : n + 1 + k ≤ n + 2 + k)) (by positivity))
private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β] {p : β → Prop}
    (hp : ComputablePred p) {f : α → β} (hf : Computable f) : ComputablePred (fun a ↦ p (f a)) :=
  have ⟨b, hb, hEq⟩ := ComputablePred.computable_iff.mp hp
  ComputablePred.computable_iff.mpr ⟨fun a ↦ b (f a), hb.comp hf, by simp [hEq]⟩
private lemma tail_freq_eventually_false {ω : ℕ → Bool}
    (hω : IsMartinLofRandomFor pathologicalBlockMeasure ω) {δq C : ℚ} (hC0 : 0 ≤ C)
    (hC : ∀ m : ℕ, 1 ≤ m → pathologicalBlockMeasure
      {Y : ℕ → Bool | (δq : ℝ) ≤ |((prefixWord Y m).count true : ℝ) / m - 1 / 2|} ≤
        ENNReal.ofReal ((C : ℝ) / (m : ℝ) ^ 2)) :
    ∃ N : ℕ, ∀ m : ℕ, N + 2 ≤ m →
      |((prefixWord ω m).count true : ℝ) / m - 1 / 2| < (δq : ℝ) := by
  let V : ℕ → Set (ℕ → Bool) := fun n ↦ {Y : ℕ → Bool |
    ∃ m : ℕ, n + 2 ≤ m ∧ (δq : ℝ) ≤ |((prefixWord Y m).count true : ℝ) / m - 1 / 2|}
  have hcast : ∀ σ : List Bool, ((δq : ℝ) ≤ |((σ.count true : ℝ) / σ.length - 1 / 2)| ↔
      δq ≤ |(wordWeight σ : ℚ) / (σ.length : ℚ) - 1 / 2|) := fun σ ↦ by
    rw [← Rat.cast_le (K := ℝ), wordWeight_def]; push_cast; rfl
  have hV_eq (n : ℕ) : V n = ⋃ (σ : List Bool) (_ : n + 2 ≤ σ.length ∧
      δq ≤ |(wordWeight σ : ℚ) / (σ.length : ℚ) - 1 / 2|), PiNat.wordCylinder σ := by
    ext Y; simp only [V, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨m, hm, hPm⟩ ↦ ⟨prefixWord Y m, ⟨(length_prefixWord Y m).symm ▸ hm,
        (hcast _).mp (by rwa [length_prefixWord])⟩, prefixWord_self_mem_wordCylinder Y m⟩,
      fun ⟨σ, ⟨hlen, hPσ⟩, hYσ⟩ ↦ ⟨σ.length, hlen, by
        rw [mem_wordCylinder_iff_prefixWord.mp hYσ]; exact (hcast _).mpr hPσ⟩⟩
  have habs : Computable (fun σ : List Bool ↦ |(wordWeight σ : ℚ) / (σ.length : ℚ) - 1 / 2|) :=
    computable_rat_abs.comp (computable_rat_sub.comp (computable_rat_div.comp
      (computable_rat_ofNat.comp computable_wordWeight)
      (computable_rat_ofNat.comp Primrec.list_length.to_comp)) (Computable.const (1 / 2 : ℚ)))
  let R : ℕ × List Bool → Prop := fun q ↦
    q.1 + 2 ≤ q.2.length ∧ δq ≤ |(wordWeight q.2 : ℚ) / (q.2.length : ℚ) - 1 / 2|
  have hR_comp : ComputablePred R := (computablePred_comp (PrimrecPred.computablePred
    Primrec.nat_le) ((Primrec.nat_add.comp Primrec.fst (Primrec.const 2)).to_comp.pair
      (Primrec.list_length.to_comp.comp Computable.snd))).and (computablePred_comp
    computablePred_rat_le ((Computable.const δq).pair (habs.comp Computable.snd)))
  let g : ℕ → ℚ := fun n ↦ C / ((n + 1 : ℕ) : ℚ); have hg_comp : Computable g :=
    computable_rat_div.comp (Computable.const C) (computable_rat_ofNat.comp Primrec.succ.to_comp)
  have hg_tend : Filter.Tendsto (fun n : ℕ ↦ (g n : ℝ)) Filter.atTop (nhds 0) :=
    (mul_zero (C : ℝ) ▸ (tendsto_const_nhds (x := (C : ℝ))).mul (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)))).congr fun n ↦ by
        dsimp only [g, Function.comp_def]; push_cast; rw [div_eq_mul_inv]
  have hV_meas (n : ℕ) : pathologicalBlockMeasure (V n) ≤ ENNReal.ofReal (g n) :=
    (measure_mono (fun Y ⟨m, hm, hPm⟩ ↦ Set.mem_iUnion.mpr ⟨m - (n + 2),
      (Nat.add_sub_of_le hm).symm ▸ hPm⟩ : V n ⊆ ⋃ k : ℕ, {Y | (δq : ℝ) ≤
        |((prefixWord Y (n + 2 + k)).count true : ℝ) / (n + 2 + k : ℕ) - 1 / 2|})).trans
      ((measure_iUnion_le _).trans ((tsum_le_tsum fun k ↦ hC (n + 2 + k) (by omega)).trans
        ((tsum_ofReal_div_sq_le (C : ℝ) (by exact_mod_cast hC0) n).trans_eq
          (by congr 1; dsimp only [g]; push_cast; rfl))))
  obtain ⟨N, hN⟩ := not_forall.mp (mt Set.mem_iInter.mpr (hω.not_mem_iInter_of_computable_rate
    hg_comp hg_tend (isUniformCEOpenSeq_iff.mpr ⟨R, hR_comp.to_re, hV_eq⟩) hV_meas))
  exact ⟨N, fun m hm ↦ lt_of_not_ge fun hge ↦ hN ⟨m, hm, hge⟩⟩
/-- Strong Law of Large Numbers for `pathologicalBlockMeasure`-Martin-Löf random sequences:
empirical frequencies `prefixProp ω m` converge to `1 / 2`. -/
theorem tendsto_prefixProp_pathological {ω : ℕ → Bool}
    (hω : IsMartinLofRandomFor pathologicalBlockMeasure ω) :
    Filter.Tendsto (prefixProp ω) Filter.atTop (nhds (1 / 2 : ℝ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨δq, hδq_pos, hδq_lt⟩ := exists_rat_btwn hε
  obtain ⟨C, hC0, hC⟩ := pathologicalBlockMeasure_abs_freq_sub_half_ge_le hδq_pos
  obtain ⟨N, hN⟩ := tail_freq_eventually_false hω hC0 hC; refine ⟨N + 2, fun m hm ↦ ?_⟩
  rw [prefixProp_apply, empProp_def, wordWeight_def, length_prefixWord, Real.dist_eq]
  exact (hN m hm).trans hδq_lt
/-- For every `pathologicalBlockMeasure`-Martin-Löf random sequence `ω`, the single-symbol
empirical entropy `prefixEntropy ω m` converges to `1`. -/
theorem tendsto_prefixEntropy_pathological {ω : ℕ → Bool}
    (hω : IsMartinLofRandomFor pathologicalBlockMeasure ω) :
    Filter.Tendsto (prefixEntropy ω) Filter.atTop (nhds 1) := by
  have hcont : Continuous PaperLib.InformationTheory.binEntropyBase2 :=
    (funext PaperLib.InformationTheory.binEntropyBase2_def).symm ▸
      Real.binEntropy_continuous.div_const (Real.log 2)
  have hhalf : PaperLib.InformationTheory.binEntropyBase2 (1 / 2 : ℝ) = 1 := by
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, PaperLib.InformationTheory.binEntropyBase2_def,
      Real.binEntropy_two_inv, div_self (Real.log_pos (by norm_num)).ne']
  exact (hhalf ▸ hcont.continuousAt.tendsto.comp (tendsto_prefixProp_pathological hω)).congr
    fun m ↦ (prefixEntropy_eq_binEntropyBase2 ω m).symm

end MeasureAndSLLN

section ComplexityBoundsAndLimit

private lemma primrec_log2 : Primrec (Nat.log 2) := by
  refine (Primrec.list_findIdx (Primrec.list_range.comp Primrec.succ)
    (Primrec.nat_lt.comp Primrec.fst (Primrec.nat_pow.comp (Primrec.const 2)
      (Primrec.succ.comp Primrec.snd))).decide.to₂).of_eq fun q ↦ ?_
  have hlen : Nat.log 2 q < (List.range (q + 1)).length := by
    simpa using Nat.lt_succ_of_le (Nat.log_le_self 2 q)
  rw [List.findIdx_eq hlen]; refine ⟨?_, fun j hj ↦ ?_⟩
  · simpa [List.getElem_range hlen] using Nat.lt_pow_succ_log_self (by decide) q
  · simp only [List.getElem_range (hj.trans hlen), decide_eq_false_iff_not, not_lt]
    exact (Nat.le_log_iff_pow_le (by decide) (by rintro rfl; simp at hj)).mp
      (Nat.succ_le_of_lt hj)
private def parseAdmissibleProg (p : List Bool) : Option (List Bool) :=
  match decodeWithIndex p with
  | none => none
  | some (k, qr) => let L := admList (ofBits (qr.take k))
    if qr.length = k + (Nat.log 2 L.length + 1) then L[ofBits (qr.drop k)]? else none
private lemma primrec_parseAdmissibleProg : Primrec parseAdmissibleProg := by
  have ha : Primrec (fun p : List Bool × (ℕ × List Bool) ↦ p.2.1) := Primrec.fst.comp Primrec.snd
  have hb : Primrec (fun p : List Bool × (ℕ × List Bool) ↦ p.2.2) := Primrec.snd.comp Primrec.snd
  have hL := primrec_admList.comp (primrec_ofBits.comp (Primrec.list_take.comp ha hb))
  have hc : PrimrecPred (fun p : List Bool × (ℕ × List Bool) ↦ p.2.2.length = p.2.1 +
      (Nat.log 2 (admList (ofBits (p.2.2.take p.2.1))).length + 1)) := Primrec.eq.comp
    (Primrec.list_length.comp hb) (Primrec.nat_add.comp ha (Primrec.succ.comp (primrec_log2.comp
      (Primrec.list_length.comp hL))))
  refine (Primrec.option_casesOn primrec_decodeWithIndex (Primrec.const none) (Primrec.ite hc
    (Primrec.list_getElem?.comp hL (primrec_ofBits.comp (Primrec.list_drop.comp ha hb)))
    (Primrec.const none)).to₂).of_eq fun p ↦ by
      cases h : decodeWithIndex p <;> simp [parseAdmissibleProg, h]
private lemma isPFM_adm :
    IsPrefixFreeMachine (fun p _ ↦ Part.ofOption (parseAdmissibleProg p)) := by
  refine isPrefixFreeMachine_iff.mpr ⟨isPlainMachine_iff.mpr
    (primrec_parseAdmissibleProg.comp Primrec.fst).to_comp.ofOption, fun _ p₁ hp₁ p₂ hp₂ hp ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Part.ofOption_dom, Option.isSome_iff_exists] at hp₁ hp₂
  obtain ⟨⟨_, hx₁⟩, ⟨_, hx₂⟩⟩ := And.intro hp₁ hp₂
  rcases hd₁ : decodeWithIndex p₁ with _ | ⟨k₁, qr₁⟩; · simp [parseAdmissibleProg, hd₁] at hx₁
  rcases hd₂ : decodeWithIndex p₂ with _ | ⟨k₂, qr₂⟩; · simp [parseAdmissibleProg, hd₂] at hx₂
  rw [decodeWithIndex_eq_some_iff] at hd₁ hd₂; subst hd₁; subst hd₂
  obtain ⟨rfl, ⟨t, rfl⟩⟩ := encodeWithIndex_isPrefix_iff.mp hp
  simp only [parseAdmissibleProg, decodeWithIndex_encodeWithIndex] at hx₁ hx₂
  split_ifs at hx₁ with hc₁; split_ifs at hx₂ with hc₂
  rw [List.take_append_of_le_length (by omega), ← hc₁, List.length_append] at hc₂
  simp [List.eq_nil_of_length_eq_zero (by omega : t.length = 0)]
private lemma ofBits_append_replicate_false (s : List Bool) (t : ℕ) :
    ofBits (s ++ List.replicate t false) = ofBits s := by
  rw [ofBits_def, ofBits_def, List.foldr_append]; congr 1
  induction t with | zero => simp | succ t ih => simp [List.replicate_succ, ih, Nat.bit]
private lemma length_bits_le_logb_add_one (m : ℕ) :
    (m.bits.length : ℝ) ≤ Real.logb 2 ((m : ℝ) + 1) + 1 := by
  rcases eq_or_ne m 0 with rfl | hm0; · simp
  have h2 := Nat.pow_log_le_self 2 hm0; rw [← Nat.log2_eq_log_two] at h2
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
    (by exact_mod_cast h2.trans (Nat.le_succ m) : (2 ^ Nat.log2 m : ℝ) ≤ (m : ℝ) + 1)
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  linarith [(by exact_mod_cast length_bits_le_log2_add_one m : (m.bits.length : ℝ) ≤
    (Nat.log2 m : ℝ) + 1)]
/-- Prefix-free Kolmogorov complexity upper bound for all admissible words of length `m`. -/
theorem prefixComplexity_admissible_upper : ∃ c : ℕ, ∀ m : ℕ, ∀ x ∈ admissibleWords m,
    (prefixComplexity x : ℝ) ≤
      ((m : ℝ) / 2) * Real.logb 2 3 + 2 * Real.logb 2 ((m : ℝ) + 1) + c := by
  obtain ⟨c₀, hc₀⟩ := prefixComplexity_le_of_isPrefixFreeMachine isPFM_adm
  refine ⟨c₀ + 5, fun m x hx ↦ ?_⟩
  obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem (mem_admList_iff.mpr hx)
  let d := Nat.log 2 (admList m).length + 1
  let r := i.bits ++ List.replicate (d - i.bits.length) false
  let p := encodeWithIndex m.bits.length (m.bits ++ r)
  have hr_len : r.length = d := by
    rw [List.length_append, List.length_replicate, Nat.add_sub_of_le ((length_bits_le_log2_add_one
      i).trans (Nat.log2_eq_log_two ▸ Nat.succ_le_succ (Nat.log_mono_right hi.le)))]
  have hp_parse : parseAdmissibleProg p = some x := by
    have hc : (m.bits ++ r).length = m.bits.length + d := by rw [List.length_append, hr_len]
    dsimp only [parseAdmissibleProg, p]; rw [decodeWithIndex_encodeWithIndex]; dsimp only
    rw [List.take_left' rfl, ofBits_bits, ite_eq_left_iff.mpr fun h ↦ absurd hc h,
      List.drop_left' rfl, ofBits_append_replicate_false, ofBits_bits]
    simpa [hxi] using List.getElem?_eq_getElem hi
  have hK : (prefixComplexity x : ℝ) ≤ ((2 * m.bits.length + 1 + d + c₀ : ℕ) : ℝ) := by
    exact_mod_cast (hc₀ p x (by simp [hp_parse])).trans_eq
      (by simp only [p, length_encodeWithIndex, List.length_append, hr_len]; omega)
  have hd_real : (d : ℝ) ≤ ((m : ℝ) / 2) * Real.logb 2 3 + 2 := by
    have hpos : 0 < (admList m).length := by
      rw [length_admList]; rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩ <;>
        simp [card_admissibleWords_two_mul, card_admissibleWords_two_mul_add_one]
    have hcard : (2 ^ Nat.log 2 (admList m).length : ℝ) ≤ ((admissibleWords m).card : ℝ) := by
      rw [← length_admList]; exact_mod_cast Nat.pow_log_le_self 2 hpos.ne'
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      (hcard.trans (card_admissibleWords_le m))
    rw [Real.logb_pow, Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one
      (by norm_num), mul_one, Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)] at hlog
    dsimp only [d]; push_cast; linarith
  push_cast at hK ⊢; linarith [length_bits_le_logb_add_one m]
private def complexityCap (t m : ℕ) : ℕ := Nat.log 2 (3 ^ m / (2 ^ (2 * t) * (m + 1) ^ 4)) / 2
private lemma primrec_complexityCap : Primrec₂ complexityCap := (Primrec.nat_div.comp
  (primrec_log2.comp (Primrec.nat_div.comp (Primrec.nat_pow.comp (Primrec.const 3) Primrec.snd)
    (Primrec.nat_mul.comp (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp
      (Primrec.const 2) Primrec.fst)) (Primrec.nat_pow.comp (Primrec.succ.comp Primrec.snd)
        (Primrec.const 4))))) (Primrec.const 2)).to₂
private lemma le_complexityCap_iff {t m k : ℕ} (h0 : 2 ^ (2 * t) * (m + 1) ^ 4 ≤ 3 ^ m) :
    2 ^ (2 * k + 2 * t) * (m + 1) ^ 4 ≤ 3 ^ m ↔ k ≤ complexityCap t m := by
  rw [pow_add, mul_assoc, ← Nat.le_div_iff_mul_le (by positivity), ← Nat.le_log_iff_pow_le
    (by decide) (Nat.div_pos h0 (by positivity)).ne']; dsimp only [complexityCap]; omega
private lemma nat_pow_ineq_iff_real {k m t : ℕ} : 2 ^ (2 * k + 2 * t) * (m + 1) ^ 4 ≤ 3 ^ m ↔
    (k : ℝ) ≤ ((m : ℝ) / 2) * Real.logb 2 3 - ((t : ℝ) + 2 * Real.logb 2 ((m + 1 : ℕ) : ℝ)) := by
  rw [← Nat.cast_le (α := ℝ), ← Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < (2 ^ (2 * k + 2 * t) * (m + 1) ^ 4 : ℕ)) (by positivity)]
  push_cast; rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; push_cast
  constructor <;> intro h <;> linarith
private lemma lower_level_measure_le (t k : ℕ) :
    pathologicalBlockMeasure (⋃ x ∈ (admissibleWords (k + 1)).filter
        (fun x ↦ 2 ^ (2 * prefixComplexity x + 2 * (t + 1)) * (k + 2) ^ 4 ≤ 3 ^ (k + 1)),
        PiNat.wordCylinder x) ≤
      ENNReal.ofReal ((2 / (2 : ℝ) ^ (t + 1)) / ((k + 2 : ℕ) : ℝ) ^ 2) := by
  classical
  let m := k + 1; let B := (admissibleWords m).filter
    (fun x ↦ 2 ^ (2 * prefixComplexity x + 2 * (t + 1)) * (m + 1) ^ 4 ≤ 3 ^ m)
  by_cases h0 : 2 ^ (2 * (t + 1)) * (m + 1) ^ 4 ≤ 3 ^ m
  · let c := complexityCap (t + 1) m
    have hBm : ((B.card : ℕ) : ℝ) ≤ (2 : ℝ) ^ c := by
      have := (finite_prefixComplexity_le c).to_subtype
      have hc := Nat.card_le_card_of_injective (fun x : {x : List Bool // x ∈ B} ↦ (⟨x.1,
        (le_complexityCap_iff h0).mp (Finset.mem_filter.mp x.2).2⟩ :
          {x | prefixComplexity x ≤ c})) fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
      rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
      exact_mod_cast hc.trans (card_prefixComplexity_le c)
    have hcm : pathologicalBlockMeasure (⋃ x ∈ B, PiNat.wordCylinder x) ≤ ENNReal.ofReal
        ((B.card : ℝ) * (3 : ℝ)⁻¹ ^ (m / 2)) := (measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun _ hx ↦ pathologicalBlockMeasure_wordCylinder_le
        (Finset.mem_filter.mp hx).1).trans_eq <| by rw [Finset.sum_const, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast])
    have hc_r : ((2 : ℝ) ^ c) ^ 2 ≤ (3 : ℝ) ^ m /
        ((2 : ℝ) ^ (2 * (t + 1)) * ((m + 1 : ℕ) : ℝ) ^ 4) := by
      rw [le_div_iff₀ (by positivity), ← pow_mul, mul_comm c 2]; exact_mod_cast show
        2 ^ (2 * c) * (2 ^ (2 * (t + 1)) * (m + 1) ^ 4) ≤ 3 ^ m from by
          rw [← mul_assoc, ← pow_add]; exact (le_complexityCap_iff h0).mpr le_rfl
    have h3_r : ((3 : ℝ)⁻¹ ^ (m / 2)) ^ 2 ≤ 3 * (3 : ℝ)⁻¹ ^ m := by
      rw [← pow_mul, mul_comm (m / 2) 2]; refine (pow_le_pow_of_le_one (by positivity)
        (by norm_num) (by omega : m - 1 ≤ 2 * (m / 2))).trans_eq ?_
      conv_rhs => rw [show m = 1 + (m - 1) by omega, pow_add, pow_one, ← mul_assoc,
        mul_inv_cancel₀ (by norm_num), one_mul]
    have hsq : (B.card : ℝ) * (3 : ℝ)⁻¹ ^ (m / 2) ≤ (2 / (2 : ℝ) ^ (t + 1)) /
        ((m + 1 : ℕ) : ℝ) ^ 2 := by
      refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) ?_
      calc ((B.card : ℝ) * (3 : ℝ)⁻¹ ^ (m / 2)) ^ 2
        _ ≤ ((2 : ℝ) ^ c) ^ 2 * ((3 : ℝ)⁻¹ ^ (m / 2)) ^ 2 := by rw [mul_pow]; gcongr
        _ ≤ _ := mul_le_mul hc_r h3_r (by positivity) (by positivity)
        _ = 3 / ((2 : ℝ) ^ (2 * (t + 1)) * ((m + 1 : ℕ) : ℝ) ^ 4) := by
          rw [inv_pow]; field_simp [pow_ne_zero m (by norm_num : (3 : ℝ) ≠ 0)]
        _ ≤ ((2 / (2 : ℝ) ^ (t + 1)) / ((m + 1 : ℕ) : ℝ) ^ 2) ^ 2 := by
          rw [div_pow, div_pow, ← pow_mul, mul_comm (t + 1) 2, show (2 : ℝ) ^ 2 = 4 by norm_num,
            show (((m + 1 : ℕ) : ℝ) ^ 2) ^ 2 = ((m + 1 : ℕ) : ℝ) ^ 4 by ring, div_div]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact (hcm.trans (ENNReal.ofReal_le_ofReal hsq)).trans_eq (by congr 3)
  · have hB0 : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ h0
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))).trans
        (Finset.mem_filter.mp hx).2)
    change pathologicalBlockMeasure (⋃ x ∈ B, PiNat.wordCylinder x) ≤ _; rw [hB0]; simp
/-- Prefix-free Kolmogorov complexity lower bound for every `pathologicalBlockMeasure`-Martin-Löf
random sequence `ω`: `K(ω^m) > (m / 2) log₂ 3 - (t₀ + 2 log₂(m + 1))` for all `m ≥ 1`. -/
theorem prefixComplexity_admissible_lower {ω : ℕ → Bool}
    (hω : IsMartinLofRandomFor pathologicalBlockMeasure ω) : ∃ t₀ : ℕ, ∀ m : ℕ, 1 ≤ m →
      ((m : ℝ) / 2) * Real.logb 2 3 - ((t₀ : ℝ) + 2 * Real.logb 2 ((m + 1 : ℕ) : ℝ)) <
        (prefixComplexity (prefixWord ω m) : ℝ) := by
  let V : ℕ → Set (ℕ → Bool) := fun t ↦ ⋃ (m : ℕ) (_ : 1 ≤ m) (x ∈ admissibleWords m)
    (_ : 2 ^ (2 * prefixComplexity x + 2 * (t + 1)) * (m + 1) ^ 4 ≤ 3 ^ m), PiNat.wordCylinder x
  have hce : IsUniformCEOpenSeq V := by
    let cL : ℕ × List Bool → ℕ := fun p ↦ p.2.length; have hcL : Primrec cL :=
      Primrec.list_length.comp Primrec.snd
    let G : ℕ × List Bool → Bool := fun p ↦ decide (1 ≤ cL p ∧
      isAdmissiblePrefixBool p.2 = true ∧ 2 ^ (2 * (p.1 + 1)) * (cL p + 1) ^ 4 ≤ 3 ^ cL p)
    have hGc : Computable G := ((Primrec.nat_le.comp (Primrec.const 1) hcL).and ((Primrec.eq.comp
      (primrec_isAdmissiblePrefixBool.comp Primrec.snd) (Primrec.const true)).and
      (Primrec.nat_le.comp (Primrec.nat_mul.comp (Primrec.nat_pow.comp (Primrec.const 2)
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp Primrec.fst)))
        (Primrec.nat_pow.comp (Primrec.succ.comp hcL) (Primrec.const 4)))
        (Primrec.nat_pow.comp (Primrec.const 3) hcL)))).decide.to_comp
    have hcp : REPred (fun p : ℕ × List Bool ↦ prefixComplexity p.2 ≤
        complexityCap (p.1 + 1) (cL p)) := REPred.of_eq (rePred_prefixComplexity_le.comp
      (Computable.snd.pair (primrec_complexityCap.to_comp.comp (Primrec.succ.to_comp.comp
        Computable.fst) hcL.to_comp))) fun _ ↦ Iff.rfl
    have hR : REPred fun p : ℕ × List Bool ↦ 1 ≤ cL p ∧ isAdmissiblePrefixBool p.2 = true ∧
        2 ^ (2 * prefixComplexity p.2 + 2 * (p.1 + 1)) * (cL p + 1) ^ 4 ≤ 3 ^ cL p :=
      REPred.of_eq ((Partrec.cond hGc hcp Partrec.none).of_eq fun p ↦ Part.ext fun u ↦ by
        cases u; cases hc : G p <;> simp [hc] : REPred (fun p ↦ G p = true ∧
          prefixComplexity p.2 ≤ complexityCap (p.1 + 1) (cL p))) fun ⟨t, x⟩ ↦ by
        simp only [G, decide_eq_true_eq, cL]; refine ⟨fun ⟨⟨hl, ha, h0⟩, hk⟩ ↦
          ⟨hl, ha, (le_complexityCap_iff h0).mpr hk⟩, fun ⟨hl, ha, hk⟩ ↦ ?_⟩
        have h0 : 2 ^ (2 * (t + 1)) * (x.length + 1) ^ 4 ≤ 3 ^ x.length :=
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))).trans hk
        exact ⟨⟨hl, ha, h0⟩, (le_complexityCap_iff h0).mp hk⟩
    refine isUniformCEOpenSeq_iff.mpr ⟨_, hR, fun t ↦ ?_⟩; ext ξ
    simp only [V, cL, Set.mem_iUnion, exists_prop, mem_admissibleWords_iff,
      ← isAdmissiblePrefixBool_eq_true_iff]
    exact ⟨fun ⟨_, hm, x, ⟨hx, ha⟩, hi, hξ⟩ ↦ by subst hx; exact ⟨x, ⟨hm, ha, hi⟩, hξ⟩,
      fun ⟨x, ⟨hm, ha, hi⟩, hξ⟩ ↦ ⟨x.length, hm, x, ⟨rfl, ha⟩, hi, hξ⟩⟩
  have hmeas (t : ℕ) : pathologicalBlockMeasure (V t) ≤ (2 : ℝ≥0∞)⁻¹ ^ t := by
    have hts := tsum_ofReal_div_sq_le (2 / (2 : ℝ) ^ (t + 1)) (by positivity) 0
    simp only [zero_add, Nat.cast_one, div_one, add_comm 2] at hts
    refine (measure_mono fun ξ hξ ↦ ?_).trans ((measure_iUnion_le _).trans
      ((tsum_le_tsum (lower_level_measure_le t)).trans (hts.trans_eq ?_)))
    · simp only [V, Set.mem_iUnion, exists_prop] at hξ; rcases hξ with ⟨m, hm, x, hx, hineq, hξx⟩
      exact Set.mem_iUnion.mpr ⟨m - 1, Set.mem_iUnion₂.mpr ⟨x, Finset.mem_filter.mpr
        ⟨by rwa [show m - 1 + 1 = m by omega], by rwa [show m - 1 + 1 = m by omega,
          show m - 1 + 2 = m + 1 by omega]⟩, hξx⟩⟩
    · rw [show 2 / (2 : ℝ) ^ (t + 1) = (2 : ℝ)⁻¹ ^ t by rw [pow_succ', inv_pow]; field_simp,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat]
  have hnot := (isMartinLofRandomFor_iff.mp hω) V (isMartinLofTestFor_iff.mpr ⟨hce, hmeas⟩)
  rw [Set.mem_iInter, not_forall] at hnot; obtain ⟨t, ht⟩ := hnot; refine ⟨t + 1, fun m hm ↦ ?_⟩
  by_contra hle; push Not at hle
  exact ht (Set.mem_iUnion₂.mpr ⟨m, hm, Set.mem_iUnion₂.mpr ⟨prefixWord ω m,
    admissible_of_isMartinLofRandomFor hω m, Set.mem_iUnion.mpr
      ⟨nat_pow_ineq_iff_real.mpr hle, prefixWord_self_mem_wordCylinder ω m⟩⟩⟩)
/-- Elementary inequality `(1 / 2) * log₂ 3 < 1`. -/
theorem half_logb_two_three_lt_one : (1 / 2 : ℝ) * Real.logb 2 3 < 1 := by
  have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num)
    (by norm_num : (3 : ℝ) < (2 : ℝ) ^ (2 : ℕ))
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlt; norm_num at hlt; linarith
/-- For every `pathologicalBlockMeasure`-Martin-Löf random sequence `ω`, `K(ω^m) / m` converges
to `(1 / 2) * log₂ 3`. -/
theorem tendsto_prefixComplexity_div_pathological {ω : ℕ → Bool}
    (hω : IsMartinLofRandomFor pathologicalBlockMeasure ω) : Filter.Tendsto
      (fun m : ℕ ↦ (prefixComplexity (prefixWord ω m) : ℝ) / m)
      Filter.atTop (nhds ((1 / 2 : ℝ) * Real.logb 2 3)) := by
  obtain ⟨c, hc⟩ := prefixComplexity_admissible_upper
  obtain ⟨t₀, ht₀⟩ := prefixComplexity_admissible_lower hω
  have hlog : Filter.Tendsto (fun m : ℕ ↦ Real.logb 2 ((m : ℝ) + 1) / m) Filter.atTop (nhds 0) :=
    ((Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 (-1) 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
      fun m ↦ by simp only [Function.comp_def, pow_one, one_mul]; ring_nf
  have hlim (a b : ℝ) : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * Real.logb 2 3 +
      (a * (m : ℝ)⁻¹ + b * (Real.logb 2 ((m : ℝ) + 1) / m)))
      Filter.atTop (nhds ((1 / 2 : ℝ) * Real.logb 2 3)) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
      tendsto_natCast_atTop_atTop)).add (tendsto_const_nhds.mul hlog))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (-(t₀ : ℝ)) (-2)) (hlim c 2)
    (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm;
      le_trans (le_of_eq (by push_cast; field_simp [hp.ne']; ring))
        (div_le_div_of_nonneg_right (ht₀ m hm).le hp.le)⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm;
      (div_le_div_of_nonneg_right (hc m _ (admissible_of_isMartinLofRandomFor hω m))
        hp.le).trans_eq (by field_simp [hp.ne']; ring)⟩)
/-- For every `pathologicalBlockMeasure`-Martin-Löf random sequence `ω`, `R(ω^m)` converges to
`(1 / 2) * log₂ 3`. -/
theorem tendsto_normalizedRatio_pathological {ω : ℕ → Bool}
    (hω : IsMartinLofRandomFor pathologicalBlockMeasure ω) : Filter.Tendsto
      (fun m : ℕ ↦ normalizedRatio (prefixWord ω m))
      Filter.atTop (nhds ((1 / 2 : ℝ) * Real.logb 2 3)) :=
  (div_one ((1 / 2 : ℝ) * Real.logb 2 3) ▸ ((tendsto_prefixComplexity_div_pathological hω).div
    (tendsto_prefixEntropy_pathological hω) one_ne_zero)).congr fun m ↦ by
      rw [Pi.div_apply, normalizedRatio_def, length_prefixWord, prefixEntropy_apply, div_div]
/-- For every `pathologicalBlockMeasure`-Martin-Löf random sequence `ω`, `KA(ω^m) / m` converges
to `(1 / 2) * log₂ 3`. -/
theorem tendsto_adjustedComplexity_div_pathological {ω : ℕ → Bool}
    (hω : IsMartinLofRandomFor pathologicalBlockMeasure ω) : Filter.Tendsto
      (fun m : ℕ ↦ adjustedComplexity (prefixWord ω m) / m)
      Filter.atTop (nhds ((1 / 2 : ℝ) * Real.logb 2 3)) :=
  (tendsto_normalizedRatio_pathological hω).congr fun m ↦ by
    rw [normalizedRatio_eq_adjustedComplexity_div_length, length_prefixWord]
/-- Pathological constrained 2-block limit theorem (Section 4.1 counterexample): for every
`pathologicalBlockMeasure`-Martin-Löf random sequence `ω`, `K(ω^m)/m`, `KA(ω^m)/m`, and `R(ω^m)`
converge to `(1 / 2) * log₂ 3 < 1`, while empirical entropy converges to `1`. -/
theorem pathological_limit_theorem {ω : ℕ → Bool}
    (hω : IsMartinLofRandomFor pathologicalBlockMeasure ω) : Filter.Tendsto
      (fun m : ℕ ↦ (prefixComplexity (prefixWord ω m) : ℝ) / m) Filter.atTop
        (nhds ((1 / 2 : ℝ) * Real.logb 2 3)) ∧ Filter.Tendsto (fun m : ℕ ↦
          adjustedComplexity (prefixWord ω m) / m) Filter.atTop
        (nhds ((1 / 2 : ℝ) * Real.logb 2 3)) ∧ Filter.Tendsto (fun m : ℕ ↦
          normalizedRatio (prefixWord ω m)) Filter.atTop
        (nhds ((1 / 2 : ℝ) * Real.logb 2 3)) ∧ (1 / 2 : ℝ) * Real.logb 2 3 < 1 :=
  ⟨tendsto_prefixComplexity_div_pathological hω, tendsto_adjustedComplexity_div_pathological hω,
    tendsto_normalizedRatio_pathological hω, half_logb_two_three_lt_one⟩

end ComplexityBoundsAndLimit

end Papers.arxiv_2512_21193
