module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Rahul Ilango, Bruno Loff,
   "Communication Complexity is NP-hard", arXiv:2507.10426, https://arxiv.org/abs/2507.10426.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10426.Defs
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# `NP` Membership of `1`-Partition and Communication Complexity (`main.tex:35-37`)

Proves that both decision problems `OnePartitionProblem` (`χ₁(f) ≤ k`) and `CommComplexity`
(`CC(f) ≤ k`) belong to `Cslib.Complexity.NP` under multi-tape Turing-machine encodings:

* `onePartitionNumber_comap_equiv`, `communicationComplexity_comap_equiv`: domain-bijection
  invariance of `χ₁` and `CC`.
* `computableInPolyTime_matLookup`, `computableInPolyTime_mkCommMatrixInstance`: polynomial-time
  matrix entry lookup and instance construction on `encCommMatrixInstance`.
* `OnePartitionProblem_mem_NP` (`main.tex:37`): polynomial-time verification of `k`-rectangle
  `1`-partition witnesses.
* `exists_pruned_protocol` and `CommComplexity_mem_NP` (`main.tex:35`): every binary protocol on
  non-empty `Fin rows × Fin cols` can be pruned to at most `rows * cols` leaves without increasing
  depth, bounding optimal protocol tree size by `2 * rows * cols` and placing `CommComplexity` in
  `NP`.
-/

public section

namespace Papers.arxiv_2507_10426

open Cslib Cslib.Communication Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Bijection invariance of `χ₁` and `CC` -/

private theorem onePartitionNumber_comap_le {X₁ Y₁ X₂ Y₂ : Type*} (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂)
    (f : X₂ → Y₂ → Bool) :
    onePartitionNumber (fun x y ↦ f (eX x) (eY y)) ≤ onePartitionNumber f := by
  by_cases htop : onePartitionNumber f = ⊤
  · simp [htop]
  · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp htop
    obtain ⟨C, hC_raw⟩ := onePartitionNumber_le_iff.mp hr.ge
    have hC := isDisjointOnePartition_iff.mp hC_raw
    rw [← hr, onePartitionNumber_le_iff]
    refine ⟨fun w ↦ (eX ⁻¹' (C w).1, eY ⁻¹' (C w).2), isDisjointOnePartition_iff.mpr
      ⟨fun w x hx y hy ↦ hC.1 w (eX x) hx (eY y) hy,
       fun w₁ w₂ x y hx₁ hy₁ hx₂ hy₂ ↦ hC.2.1 w₁ w₂ (eX x) (eY y) hx₁ hy₁ hx₂ hy₂,
       fun x y hxy ↦ hC.2.2 (eX x) (eY y) hxy⟩⟩

/-- `onePartitionNumber` is invariant under domain equivalences `eX : X₁ ≃ X₂`, `eY : Y₁ ≃ Y₂`. -/
public theorem onePartitionNumber_comap_equiv {X₁ Y₁ X₂ Y₂ : Type*} (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂)
    (f : X₂ → Y₂ → Bool) :
    onePartitionNumber (fun x y ↦ f (eX x) (eY y)) = onePartitionNumber f := by
  apply le_antisymm (onePartitionNumber_comap_le eX eY f)
  simpa using onePartitionNumber_comap_le eX.symm eY.symm (fun x y ↦ f (eX x) (eY y))

/-- `communicationComplexity` is invariant under domain equivalences. -/
public theorem communicationComplexity_comap_equiv {X₁ Y₁ X₂ Y₂ : Type*} (eX : X₁ ≃ X₂)
    (eY : Y₁ ≃ Y₂) (f : X₂ → Y₂ → Bool) :
    communicationComplexity (fun x y ↦ f (eX x) (eY y)) = communicationComplexity f := by
  apply le_antisymm (Protocol.ecomplexityFun_comap_le f eX eY)
  have h := Protocol.ecomplexityFun_comap_le (fun x y ↦ f (eX x) (eY y)) eX.symm eY.symm
  simpa using h

/-- Every `rows × cols` Boolean matrix has `χ₁(M) ≤ rows * cols`. -/
public theorem onePartitionNumber_le_mul {rows cols : ℕ} (M : Fin rows → Fin cols → Bool) :
    onePartitionNumber M ≤ (rows * cols : ℕ) := by
  rw [onePartitionNumber_le_iff]
  let C₀ : Fin rows × Fin cols → Set (Fin rows) × Set (Fin cols) := fun p ↦
    if M p.1 p.2 = true then ({p.1}, {p.2}) else (∅, ∅)
  refine ⟨C₀ ∘ finProdFinEquiv.symm, isDisjointOnePartition_iff.mpr
    ⟨fun w x hx y hy ↦ ?_, fun w₁ w₂ x y hx₁ hy₁ hx₂ hy₂ ↦ ?_, fun x y hxy ↦ ?_⟩⟩
  · dsimp only [Function.comp_apply, C₀] at hx hy
    split_ifs at hx hy with hm
    · simp only [Set.mem_singleton_iff] at hx hy
      rwa [hx, hy]
    · exact hx.elim
  · apply finProdFinEquiv.symm.injective
    dsimp only [Function.comp_apply, C₀] at hx₁ hy₁ hx₂ hy₂
    split_ifs at hx₁ hy₁ with hm₁
    · split_ifs at hx₂ hy₂ with hm₂
      · simp only [Set.mem_singleton_iff] at hx₁ hy₁ hx₂ hy₂
        exact Prod.ext (hx₁.symm.trans hx₂) (hy₁.symm.trans hy₂)
      · exact hx₂.elim
    · exact hx₁.elim
  · refine ⟨finProdFinEquiv (x, y), ?_⟩
    simp [C₀, hxy]

/-! ### Polynomial-time matrix lookup and construction on `CommMatrixInstance` -/

/-- Decoded row list of `x.matrix` extracted from `encBoolMatrix`. -/
public def matRows (x : CommMatrixInstance) : List (List Bool) :=
  frames (encBoolMatrix x.rows x.cols x.matrix)

public theorem matRows_eq (x : CommMatrixInstance) :
    matRows x = (List.ofFn x.matrix).map List.ofFn := by
  simp [matRows, encBoolMatrix_eq_encList, frames_encList, Function.comp_def]

/-- Total Boolean lookup of entry `(i, j)` in `x : CommMatrixInstance`. -/
public def matLookup (x : CommMatrixInstance) (i j : ℕ) : Bool :=
  ((matRows x).getD i []).getD j false

public theorem matLookup_eq (x : CommMatrixInstance) (i : Fin x.rows) (j : Fin x.cols) :
    matLookup x i.val j.val = x.matrix i j := by
  simp [matLookup, matRows_eq, List.getD_eq_getElem?_getD]

@[local fun_prop]
private theorem computableInPolyTime_matRows :
    ComputableInPolyTime matRows encCommMatrixInstance (encList encBits) :=
  computableInPolyTime_frames.comp (encCommMatrixInstance_matrix_polyTime id')

@[fun_prop]
public theorem computableInPolyTime_matLookup :
    ComputableInPolyTime (fun p : (CommMatrixInstance × ℕ) × ℕ ↦ matLookup p.1.1 p.1.2 p.2)
      (encPair (encPair encCommMatrixInstance encUnary) encUnary) encBool := by
  let E := encPair (encPair encCommMatrixInstance encUnary) encUnary
  have env : ComputableInPolyTime id E E := id'
  exact bitsGetDWithInput
    (listGetDWithInput (computableInPolyTime_matRows.comp env.fst'.fst') env.fst'.snd' [])
    env.snd' false

/-- Construct a `CommMatrixInstance` in polynomial time from unary dimensions `rowsFn`, `colsFn`,
a polynomial-time entry predicate `entryFn`, and a binary threshold `kFn`. -/
public theorem computableInPolyTime_mkCommMatrixInstance {γ : Type} {encIn : γ ↪ List Bool}
    {rowsFn colsFn : γ → ℕ} {entryFn : γ → ℕ → ℕ → Bool} {kFn : γ → ℕ}
    (hrows : ComputableInPolyTime rowsFn encIn encUnary)
    (hcols : ComputableInPolyTime colsFn encIn encUnary)
    (hentry : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ ↦ entryFn p.1.1 p.1.2 p.2)
      (encPair (encPair encIn encUnary) encUnary) encBool)
    (hk : ComputableInPolyTime kFn encIn encNat) :
    ComputableInPolyTime
      (fun x ↦ CommMatrixInstance.mk (rowsFn x) (colsFn x)
        (fun i j ↦ entryFn x i.val j.val) (kFn x))
      encIn encCommMatrixInstance := by
  have hrowWord : ComputableInPolyTime
      (fun p : γ × ℕ ↦ (List.range (colsFn p.1)).map fun c ↦ entryFn p.1 p.2 c)
      (encPair encIn encUnary) encBits :=
    mapToBitsWithInput (range.comp (hcols.comp (fst encIn encUnary))) hentry
  have htable : ComputableInPolyTime
      (fun x : γ ↦ (List.range (rowsFn x)).map fun r ↦
        (List.range (colsFn x)).map fun c ↦ entryFn x r c)
      encIn (encList encBits) :=
    mapWithInput (range.comp hrows) hrowWord
  have hmatBits : ComputableInPolyTime
      (fun x : γ ↦ encBoolMatrix (rowsFn x) (colsFn x) (fun i j ↦ entryFn x i.val j.val))
      encIn encBits := by
    have hraw := (of_eq (f := encList encBits) (encIn := encList encBits) (encOut := encBits)
      fun _ ↦ rfl).comp htable
    refine hraw.of_enc_eq fun x ↦ ?_
    change encBoolMatrix (rowsFn x) (colsFn x) (fun i j ↦ entryFn x i.val j.val) =
      encList encBits ((List.range (rowsFn x)).map fun r ↦
        (List.range (colsFn x)).map fun c ↦ entryFn x r c)
    apply congrArg (encList encBits)
    apply List.ext_getElem (by simp)
    intro r hr1 hr2
    simp only [List.length_map, List.length_ofFn] at hr1
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range]
    apply List.ext_getElem (by simp)
    intro c hc1 _
    simp only [List.length_ofFn] at hc1
    simp [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  exact encCommMatrixInstance_mk_polyTime hrows hcols hmatBits hk

/-! ### `OnePartitionProblem ∈ NP` (`main.tex:37`) -/

private abbrev RectWitness := List (List Bool × List Bool)

private abbrev encRectWitness : RectWitness ↪ List Bool :=
  encList (encPair encBits encBits)

private def decRectWitness : Decoder encRectWitness :=
  Decoder.list (Decoder.pair Decoder.bits Decoder.bits)

private def checkOnePartition (p : CommMatrixInstance × RectWitness) : Bool :=
  let x := p.1
  let rects := p.2
  decide (rects.length ≤ x.k) &&
    (rects.all fun rc ↦
      (List.range x.rows).all fun i ↦
        (List.range x.cols).all fun j ↦
          !(rc.1.getD i false && rc.2.getD j false) || matLookup x i j) &&
    (List.range x.rows).all fun i ↦
      (List.range x.cols).all fun j ↦
        !(matLookup x i j) ||
          ((rects.countP fun rc ↦ rc.1.getD i false && rc.2.getD j false) == 1)

private theorem computableInPolyTime_checkOnePartition :
    ComputableInPolyTime checkOnePartition
      (encPair encCommMatrixInstance encRectWitness) encBool := by
  have hx := fst encCommMatrixInstance encRectWitness
  have hrects := snd encCommMatrixInstance encRectWitness
  have hlen : ComputableInPolyTime (fun p : CommMatrixInstance × RectWitness ↦
      decide (p.2.length ≤ p.1.k))
      (encPair encCommMatrixInstance encRectWitness) encBool :=
    binary_le.comp
      ((unary_to_binary.comp ((length_list (encPair encBits encBits)).comp hrects)).prod
        (encCommMatrixInstance_k_polyTime hx))
  have hmono : ComputableInPolyTime (fun p : CommMatrixInstance × RectWitness ↦
      p.2.all fun rc ↦
        (List.range p.1.rows).all fun i ↦
          (List.range p.1.cols).all fun j ↦
            !(rc.1.getD i false && rc.2.getD j false) || matLookup p.1 i j)
      (encPair encCommMatrixInstance encRectWitness) encBool := by
    let E0 := encPair encCommMatrixInstance encRectWitness
    let E1 := encPair E0 (encPair encBits encBits)
    let E2 := encPair E1 encUnary
    let E3 := encPair E2 encUnary
    have e1 : ComputableInPolyTime id E1 E1 := id'
    have e2 : ComputableInPolyTime id E2 E2 := id'
    have e3 : ComputableInPolyTime id E3 E3 := id'
    apply allWithInput hrects
    apply allWithInput (range.comp (encCommMatrixInstance_rows_polyTime e1.fst'.fst'))
    apply allWithInput (range.comp (encCommMatrixInstance_cols_polyTime e2.fst'.fst'.fst'))
    have hrc1 := bitsGetDWithInput e3.fst'.fst'.snd'.fst' e3.fst'.snd' false
    have hrc2 := bitsGetDWithInput e3.fst'.fst'.snd'.snd' e3.snd' false
    have hml := computableInPolyTime_matLookup.comp
      ((e3.fst'.fst'.fst'.fst'.prod e3.fst'.snd').prod e3.snd')
    exact bool_or' (bool_not.comp (bool_and' hrc1 hrc2)) hml
  have hcov : ComputableInPolyTime (fun p : CommMatrixInstance × RectWitness ↦
      (List.range p.1.rows).all fun i ↦
        (List.range p.1.cols).all fun j ↦
          !(matLookup p.1 i j) ||
            ((p.2.countP fun rc ↦ rc.1.getD i false && rc.2.getD j false) == 1))
      (encPair encCommMatrixInstance encRectWitness) encBool := by
    let F0 := encPair encCommMatrixInstance encRectWitness
    let F1 := encPair F0 encUnary
    let F2 := encPair F1 encUnary
    let F3 := encPair F2 (encPair encBits encBits)
    have f1 : ComputableInPolyTime id F1 F1 := id'
    have f2 : ComputableInPolyTime id F2 F2 := id'
    have f3 : ComputableInPolyTime id F3 F3 := id'
    apply allWithInput (range.comp (encCommMatrixInstance_rows_polyTime hx))
    apply allWithInput (range.comp (encCommMatrixInstance_cols_polyTime f1.fst'.fst'))
    have hcnt : ComputableInPolyTime
        (fun q : ((CommMatrixInstance × RectWitness) × ℕ) × ℕ ↦
          q.1.1.2.countP fun rc ↦ rc.1.getD q.1.2 false && rc.2.getD q.2 false)
        F2 encUnary := by
      apply countPWithInput f2.fst'.fst'.snd'
      have h1 := bitsGetDWithInput f3.snd'.fst' f3.fst'.fst'.snd' false
      have h2 := bitsGetDWithInput f3.snd'.snd' f3.fst'.snd' false
      exact bool_and' h1 h2
    have hml := computableInPolyTime_matLookup.comp
      ((f2.fst'.fst'.fst'.prod f2.fst'.snd').prod f2.snd')
    exact bool_or' (bool_not.comp hml) (unary_beq hcnt (const 1))
  unfold checkOnePartition
  exact bool_and' (bool_and' hlen hmono) hcov

private theorem countP_eq_finset_card_filter {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = (Finset.univ.filter fun t : Fin l.length ↦ p l[t] = true).card := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.countP_cons, ih, Finset.card_filter, Finset.card_filter]
    let e : Fin (a :: tl).length ≃ Fin (tl.length + 1) := finCongr List.length_cons
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
    simp [e, Nat.add_comm]

/-- **`OnePartitionProblem ∈ NP` (`main.tex:37`):** deciding `χ₁(f) ≤ k` belongs to `NP`. -/
public theorem OnePartitionProblem_mem_NP :
    OnePartitionProblem ∈ NP encCommMatrixInstance := by
  let poly : Polynomial ℕ := 6 * Polynomial.X ^ 3 + 5 * Polynomial.X ^ 2 + 1
  refine mem_NP_of_check decRectWitness computableInPolyTime_checkOnePartition
    (p := poly) (fun x rects hchk ↦ ?_) (fun x hx ↦ ?_)
  · simp only [checkOnePartition, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
    obtain ⟨⟨hlen, hmono⟩, hcov⟩ := hchk
    let r := rects.length
    let C : Fin r → Set (Fin x.rows) × Set (Fin x.cols) := fun t ↦
      ({i | (rects[t]).1.getD i.val false = true}, {j | (rects[t]).2.getD j.val false = true})
    have hpart : IsDisjointOnePartition x.matrix C := by
      refine isDisjointOnePartition_iff.mpr
        ⟨fun t i hi j hj ↦ ?_, fun t₁ t₂ i j hi₁ hj₁ hi₂ hj₂ ↦ ?_, fun i j hij ↦ ?_⟩
      · have hm := hmono rects[t] (List.getElem_mem _) i.val i.isLt j.val j.isLt
        have htrue : matLookup x i.val j.val = true :=
          hm.resolve_left (by simp [C] at hi hj; simp [hi, hj])
        rwa [matLookup_eq] at htrue
      · have hm := hmono rects[t₁] (List.getElem_mem _) i.val i.isLt j.val j.isLt
        have htrue : matLookup x i.val j.val = true :=
          hm.resolve_left (by simp [C] at hi₁ hj₁; simp [hi₁, hj₁])
        have hc1 := (hcov i.val i.isLt j.val j.isLt).resolve_left (by simp [htrue])
        rw [countP_eq_finset_card_filter, Finset.card_eq_one] at hc1
        obtain ⟨t₀, ht₀⟩ := hc1
        have hmem1 : t₁ ∈ ({t₀} : Finset (Fin r)) := by
          rw [← ht₀]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Bool.and_eq_true]; exact ⟨hi₁,
            hj₁⟩⟩
        have hmem2 : t₂ ∈ ({t₀} : Finset (Fin r)) := by
          rw [← ht₀]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Bool.and_eq_true]; exact ⟨hi₂,
            hj₂⟩⟩
        exact (Finset.mem_singleton.mp hmem1).trans (Finset.mem_singleton.mp hmem2).symm
      · have hml : matLookup x i.val j.val = true := by rwa [matLookup_eq]
        have hc1 := (hcov i.val i.isLt j.val j.isLt).resolve_left (by simp [hml])
        rw [countP_eq_finset_card_filter, Finset.card_eq_one] at hc1
        obtain ⟨t₀, ht₀⟩ := hc1
        have hmem : t₀ ∈ Finset.univ.filter (fun t : Fin r ↦
            ((rects[t]).1.getD i.val false && (rects[t]).2.getD j.val false) = true) := by
          rw [ht₀]; exact Finset.mem_singleton_self t₀
        have hp := (Finset.mem_filter.mp hmem).2
        simp only [Bool.and_eq_true] at hp
        exact ⟨t₀, hp.1, hp.2⟩
    have hle_r : onePartitionNumber x.matrix ≤ (r : ℕ) := onePartitionNumber_le_iff.mpr ⟨C, hpart⟩
    exact hle_r.trans (by exact_mod_cast hlen)
  · have hx' : onePartitionNumber x.matrix ≤ (x.k : ℕ) := mem_OnePartitionProblem_iff.mp hx
    have hmul := onePartitionNumber_le_mul x.matrix
    let r := min (x.rows * x.cols) x.k
    have hr_le : onePartitionNumber x.matrix ≤ (r : ℕ) := by
      rcases le_total (x.rows * x.cols) x.k with h | h
      · simpa [r, min_eq_left h] using hmul
      · simpa [r, min_eq_right h] using hx'
    obtain ⟨C, hC_raw⟩ := onePartitionNumber_le_iff.mp hr_le
    have hC := isDisjointOnePartition_iff.mp hC_raw
    classical
    let rects : RectWitness := (List.finRange r).map fun t ↦
      (List.ofFn (fun i : Fin x.rows ↦ decide (i ∈ (C t).1)),
       List.ofFn (fun j : Fin x.cols ↦ decide (j ∈ (C t).2)))
    refine ⟨rects, ?_, ?_⟩
    · simp only [checkOnePartition, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [rects, List.length_map, List.length_finRange]
        exact min_le_right _ _
      · intro rc hrc i hi j hj
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hrc
        by_cases hmem : (⟨i, hi⟩ : Fin x.rows) ∈ (C t).1 ∧ (⟨j, hj⟩ : Fin x.cols) ∈ (C t).2
        · right
          rw [matLookup_eq x ⟨i, hi⟩ ⟨j, hj⟩]
          exact hC.1 t ⟨i, hi⟩ hmem.1 ⟨j, hj⟩ hmem.2
        · left
          rcases not_and_or.mp hmem with hni | hnj
          · simp [List.getD_eq_getElem?_getD, hi, hni]
          · simp [List.getD_eq_getElem?_getD, hj, hnj]
      · intro i hi j hj
        by_cases hml : matLookup x i j = true
        · right
          have hij : x.matrix ⟨i, hi⟩ ⟨j, hj⟩ = true := by rwa [← matLookup_eq]
          obtain ⟨t₀, hx₀, hy₀⟩ := hC.2.2 ⟨i, hi⟩ ⟨j, hj⟩ hij
          rw [countP_eq_finset_card_filter]
          have hcard1 : (Finset.univ.filter fun t : Fin rects.length ↦
              ((rects[t]).1.getD i false && (rects[t]).2.getD j false) = true) =
              {⟨t₀.val, by simp [rects]⟩} := by
            ext ⟨t, ht⟩
            have ht' : t < r := by simpa [rects] using ht
            have hget : rects[t] =
                (List.ofFn (fun i' : Fin x.rows ↦ decide (i' ∈ (C ⟨t, ht'⟩).1)),
                 List.ofFn (fun j' : Fin x.cols ↦ decide (j' ∈ (C ⟨t, ht'⟩).2))) := by
              simp [rects]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff, Fin.getElem_fin, hget, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
              hi, hj, ↓reduceDIte, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨fun ⟨h1, h2⟩ ↦ congrArg Fin.val (hC.2.1 ⟨t, ht'⟩ t₀ _ _ h1 h2 hx₀ hy₀),
              fun h ↦ by
                have hteq : (⟨t, ht'⟩ : Fin r) = t₀ := Fin.ext h
                subst hteq
                exact ⟨hx₀, hy₀⟩⟩
          rw [hcard1, Finset.card_singleton]
        · left; simpa using hml
    · set L := (encCommMatrixInstance x).length
      have hrowsL : x.rows ≤ L := by
        have h := encCommMatrixInstance_rows_length_le x
        rwa [encUnary_apply, List.length_replicate] at h
      have hcolsL : x.cols ≤ L := by
        have h := encCommMatrixInstance_cols_length_le x
        rwa [encUnary_apply, List.length_replicate] at h
      have hrL : r ≤ L * L :=
        (min_le_left _ _).trans (Nat.mul_le_mul hrowsL hcolsL)
      have helem : ∀ rc ∈ rects, (encPair encBits encBits rc).length ≤ 3 * L + 1 := by
        intro rc hrc
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hrc
        simp only [length_encPair, encBits_apply, List.length_ofFn]
        omega
      have hlist := length_encList_le (encPair encBits encBits) rects helem
      simp only [rects, List.length_map, List.length_finRange] at hlist
      have hpoly : poly.eval L = 6 * L ^ 3 + 5 * L ^ 2 + 1 := by simp [poly]
      rw [hpoly]
      calc (encRectWitness rects).length
          ≤ r * (2 * (3 * L + 1) + 1) := hlist
        _ = r * (6 * L + 3) := by ring
        _ ≤ (L * L) * (6 * L + 3) := Nat.mul_le_mul_right _ hrL
        _ ≤ 6 * L ^ 3 + 5 * L ^ 2 + 1 := by nlinarith

/-! ### Protocol pruning (`leafCount ≤ rows * cols`) and `CommComplexity ∈ NP` (`main.tex:35`) -/

private theorem exists_pruned_on_rect {rows cols : ℕ}
    (p : Protocol (Fin rows) (Fin cols) Bool)
    (A : Finset (Fin rows)) (B : Finset (Fin cols))
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ q : Protocol (Fin rows) (Fin cols) Bool,
      (∀ i ∈ A, ∀ j ∈ B, q.run i j = p.run i j) ∧
      q.depth ≤ p.depth ∧
      q.leafCount ≤ A.card * B.card := by
  induction p generalizing A B with
  | output z =>
    exact ⟨.output z, fun _ _ _ _ ↦ rfl, le_rfl, Nat.mul_pos hA.card_pos hB.card_pos⟩
  | alice send p₀ p₁ ih₀ ih₁ =>
    let A₀ := A.filter fun i ↦ send i = false
    let A₁ := A.filter fun i ↦ send i = true
    have hcard_sum : A₀.card + A₁.card = A.card := by
      have hu : A₀ ∪ A₁ = A := by
        ext i; simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter]
        cases send i <;> simp
      have hd : Disjoint A₀ A₁ := by
        refine Finset.disjoint_left.mpr fun i h0 h1 ↦ ?_
        have e0 := (Finset.mem_filter.mp h0).2
        have e1 := (Finset.mem_filter.mp h1).2
        exact Bool.noConfusion (e0.symm.trans e1)
      rw [← Finset.card_union_of_disjoint hd, hu]
    by_cases h0 : A₀.Nonempty
    · by_cases h1 : A₁.Nonempty
      · obtain ⟨q₀, hr₀, hd₀, hl₀⟩ := ih₀ A₀ B h0 hB
        obtain ⟨q₁, hr₁, hd₁, hl₁⟩ := ih₁ A₁ B h1 hB
        refine ⟨.alice send q₀ q₁, fun i hi j hj ↦ ?_, ?_, ?_⟩
        · simp only [Protocol.run_alice]
          cases hs : send i
          · exact hr₀ i (Finset.mem_filter.mpr ⟨hi, hs⟩) j hj
          · exact hr₁ i (Finset.mem_filter.mpr ⟨hi, hs⟩) j hj
        · simp only [Protocol.depth_alice]; omega
        · simp only [Protocol.leafCount_alice]
          calc q₀.leafCount + q₁.leafCount
              ≤ A₀.card * B.card + A₁.card * B.card := Nat.add_le_add hl₀ hl₁
            _ = (A₀.card + A₁.card) * B.card := (Nat.add_mul _ _ _).symm
            _ = A.card * B.card := by rw [hcard_sum]
      · obtain ⟨q₀, hr₀, hd₀, hl₀⟩ := ih₀ A₀ B h0 hB
        refine ⟨q₀, fun i hi j hj ↦ ?_, hd₀.trans (by simp; omega), ?_⟩
        · have hs : send i = false := by
            cases hsi : send i
            · rfl
            · exact absurd ⟨i, Finset.mem_filter.mpr ⟨hi, hsi⟩⟩ h1
          simpa [Protocol.run_alice, hs] using hr₀ i (Finset.mem_filter.mpr ⟨hi, hs⟩) j hj
        · exact hl₀.trans (Nat.mul_le_mul_right _ (by omega))
    · have h1 : A₁.Nonempty := by
        obtain ⟨i₀, hi₀⟩ := hA
        have hs : send i₀ = true := by
          cases hsi : send i₀
          · exact absurd ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hsi⟩⟩ h0
          · rfl
        exact ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hs⟩⟩
      obtain ⟨q₁, hr₁, hd₁, hl₁⟩ := ih₁ A₁ B h1 hB
      refine ⟨q₁, fun i hi j hj ↦ ?_, hd₁.trans (by simp; omega), ?_⟩
      · have hs : send i = true := by
          cases hsi : send i
          · exact absurd ⟨i, Finset.mem_filter.mpr ⟨hi, hsi⟩⟩ h0
          · rfl
        simpa [Protocol.run_alice, hs] using hr₁ i (Finset.mem_filter.mpr ⟨hi, hs⟩) j hj
      · exact hl₁.trans (Nat.mul_le_mul_right _ (by omega))
  | bob send p₀ p₁ ih₀ ih₁ =>
    let B₀ := B.filter fun j ↦ send j = false
    let B₁ := B.filter fun j ↦ send j = true
    have hcard_sum : B₀.card + B₁.card = B.card := by
      have hu : B₀ ∪ B₁ = B := by
        ext j; simp only [B₀, B₁, Finset.mem_union, Finset.mem_filter]
        cases send j <;> simp
      have hd : Disjoint B₀ B₁ := by
        refine Finset.disjoint_left.mpr fun j h0 h1 ↦ ?_
        have e0 := (Finset.mem_filter.mp h0).2
        have e1 := (Finset.mem_filter.mp h1).2
        exact Bool.noConfusion (e0.symm.trans e1)
      rw [← Finset.card_union_of_disjoint hd, hu]
    by_cases h0 : B₀.Nonempty
    · by_cases h1 : B₁.Nonempty
      · obtain ⟨q₀, hr₀, hd₀, hl₀⟩ := ih₀ A B₀ hA h0
        obtain ⟨q₁, hr₁, hd₁, hl₁⟩ := ih₁ A B₁ hA h1
        refine ⟨.bob send q₀ q₁, fun i hi j hj ↦ ?_, ?_, ?_⟩
        · simp only [Protocol.run_bob]
          cases hs : send j
          · exact hr₀ i hi j (Finset.mem_filter.mpr ⟨hj, hs⟩)
          · exact hr₁ i hi j (Finset.mem_filter.mpr ⟨hj, hs⟩)
        · simp only [Protocol.depth_bob]; omega
        · simp only [Protocol.leafCount_bob]
          calc q₀.leafCount + q₁.leafCount
              ≤ A.card * B₀.card + A.card * B₁.card := Nat.add_le_add hl₀ hl₁
            _ = A.card * (B₀.card + B₁.card) := (Nat.mul_add _ _ _).symm
            _ = A.card * B.card := by rw [hcard_sum]
      · obtain ⟨q₀, hr₀, hd₀, hl₀⟩ := ih₀ A B₀ hA h0
        refine ⟨q₀, fun i hi j hj ↦ ?_, hd₀.trans (by simp; omega), ?_⟩
        · have hs : send j = false := by
            cases hsj : send j
            · rfl
            · exact absurd ⟨j, Finset.mem_filter.mpr ⟨hj, hsj⟩⟩ h1
          simpa [Protocol.run_bob, hs] using hr₀ i hi j (Finset.mem_filter.mpr ⟨hj, hs⟩)
        · exact hl₀.trans (Nat.mul_le_mul_left _ (by omega))
    · have h1 : B₁.Nonempty := by
        obtain ⟨j₀, hj₀⟩ := hB
        have hs : send j₀ = true := by
          cases hsj : send j₀
          · exact absurd ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, hsj⟩⟩ h0
          · rfl
        exact ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, hs⟩⟩
      obtain ⟨q₁, hr₁, hd₁, hl₁⟩ := ih₁ A B₁ hA h1
      refine ⟨q₁, fun i hi j hj ↦ ?_, hd₁.trans (by simp; omega), ?_⟩
      · have hs : send j = true := by
          cases hsj : send j
          · exact absurd ⟨j, Finset.mem_filter.mpr ⟨hj, hsj⟩⟩ h0
          · rfl
        simpa [Protocol.run_bob, hs] using hr₁ i hi j (Finset.mem_filter.mpr ⟨hj, hs⟩)
      · exact hl₁.trans (Nat.mul_le_mul_left _ (by omega))

/-- Every binary protocol on non-empty `Fin rows × Fin cols` can be pruned to at most `rows * cols`
leaves without increasing depth (`main.tex:35`). -/
public theorem exists_pruned_protocol {rows cols : ℕ} (hr : 0 < rows) (hc : 0 < cols)
    (p : Protocol (Fin rows) (Fin cols) Bool) :
    ∃ q : Protocol (Fin rows) (Fin cols) Bool,
      q.run = p.run ∧ q.depth ≤ p.depth ∧ q.leafCount ≤ rows * cols := by
  have hA : (Finset.univ : Finset (Fin rows)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have hB : (Finset.univ : Finset (Fin cols)).Nonempty := ⟨⟨0, hc⟩, Finset.mem_univ _⟩
  obtain ⟨q, hrun, hd, hl⟩ := exists_pruned_on_rect p Finset.univ Finset.univ hA hB
  refine ⟨q, funext fun i ↦ funext fun j ↦ hrun i (Finset.mem_univ _) j (Finset.mem_univ _),
    hd, ?_⟩
  simpa using hl

private abbrev ProtoNode := (ℕ × (ℕ × ℕ)) × (List Bool × List Bool)

private abbrev encProtoNode : ProtoNode ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encBits encBits)

private abbrev encProtoWitness : List ProtoNode ↪ List Bool :=
  encList encProtoNode

private def decProtoWitness : Decoder encProtoWitness :=
  Decoder.list
    (Decoder.pair (Decoder.pair Decoder.unary (Decoder.pair Decoder.unary Decoder.unary))
      (Decoder.pair Decoder.bits Decoder.bits))

private def protoDepthStep (depths : List ℕ) (nd : ProtoNode) : List ℕ :=
  let d :=
    if decide (nd.1.1 < 2) then 0
    else 1 + max (depths.getD nd.1.2.1 0) (depths.getD nd.1.2.2 0)
  depths ++ [d]

private def protoDepths (nodes : List ProtoNode) : List ℕ :=
  nodes.foldl protoDepthStep []

private def protoEvalStep (i j : ℕ) (vals : List Bool) (nd : ProtoNode) : List Bool :=
  let b :=
    if nd.1.1 == 0 then false
    else if nd.1.1 == 1 then true
    else if nd.1.1 == 2 then
      if nd.2.1.getD i false then vals.getD nd.1.2.2 false else vals.getD nd.1.2.1 false
    else
      if nd.2.2.getD j false then vals.getD nd.1.2.2 false else vals.getD nd.1.2.1 false
  vals ++ [b]

private def protoEval (nodes : List ProtoNode) (i j : ℕ) : Bool :=
  (nodes.foldl (protoEvalStep i j) []).getD (nodes.length - 1) false

private def checkCommProtocol (p : CommMatrixInstance × List ProtoNode) : Bool :=
  let x := p.1
  let nodes := p.2
  if decide (x.rows = 0) || decide (x.cols = 0) then
    true
  else
    decide (1 ≤ nodes.length) &&
      (nodes.zipIdx.all fun e ↦
        decide (e.1.1.1 < 2) || (decide (e.1.1.2.1 < e.2) && decide (e.1.1.2.2 < e.2))) &&
      decide ((protoDepths nodes).getD (nodes.length - 1) 0 ≤ x.k) &&
      (List.range x.rows).all fun i ↦
        (List.range x.cols).all fun j ↦
          protoEval nodes i j == matLookup x i j

private theorem protoDepths_bound :
    ∀ (nodes : List ProtoNode) (dPfx : List ℕ),
      (∀ d ∈ dPfx, d ≤ dPfx.length) →
      ∀ d ∈ nodes.foldl protoDepthStep dPfx, d ≤ dPfx.length + nodes.length
  | [], dPfx, h => by simpa using h
  | nd :: tl, dPfx, h => by
    have hstep : ∀ d ∈ protoDepthStep dPfx nd, d ≤ (protoDepthStep dPfx nd).length := by
      intro d hd
      simp only [protoDepthStep, List.mem_append, List.mem_singleton, List.length_append,
        List.length_singleton] at hd ⊢
      rcases hd with hd | rfl
      · exact (h d hd).trans (Nat.le_succ _)
      · split_ifs with hlt
        · omega
        · have h1 : dPfx.getD nd.1.2.1 0 ≤ dPfx.length := by
            by_cases hc : nd.1.2.1 < dPfx.length
            · rw [List.getD_eq_getElem _ _ hc]
              exact h _ (List.getElem_mem _)
            · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hc)]
          have h2 : dPfx.getD nd.1.2.2 0 ≤ dPfx.length := by
            by_cases hc : nd.1.2.2 < dPfx.length
            · rw [List.getD_eq_getElem _ _ hc]
              exact h _ (List.getElem_mem _)
            · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hc)]
          omega
    have ih := protoDepths_bound tl (protoDepthStep dPfx nd) hstep
    intro d hd
    have hlen : (protoDepthStep dPfx nd).length = dPfx.length + 1 := by simp [protoDepthStep]
    have := ih d hd
    simp only [List.length_cons]
    omega

private theorem computableInPolyTime_protoDepths :
    ComputableInPolyTime protoDepths encProtoWitness (encList encUnary) := by
  unfold protoDepths
  let E := encPair (encPair encProtoWitness (encList encUnary)) encProtoNode
  have env : ComputableInPolyTime id E E := id'
  have hstep : ComputableInPolyTime
      (fun q : (List ProtoNode × List ℕ) × ProtoNode ↦ protoDepthStep q.1.2 q.2)
      E (encList encUnary) := by
    unfold protoDepthStep
    have hlt2 : ComputableInPolyTime
        (fun q : (List ProtoNode × List ℕ) × ProtoNode ↦ decide (q.2.1.1 < 2)) E encBool :=
      unary_lt.comp (env.snd'.fst'.fst'.prod (const 2))
    have hd0 := listGetDWithInput env.fst'.snd' env.snd'.fst'.snd'.fst' 0
    have hd1 := listGetDWithInput env.fst'.snd' env.snd'.fst'.snd'.snd' 0
    have hval := hlt2.ite (const 0)
      (unary_add' (const 1) (unary_max.comp (hd0.prod hd1)))
    exact (listAppend encUnary).comp
      (env.fst'.snd'.prod ((cons encUnary).comp (hval.prod (const []))))
  refine foldlWith (encA := encProtoNode) (encL := encProtoWitness) (encB := encList encUnary)
    (par := id) (list := id) (step := fun _ acc nd ↦ protoDepthStep acc nd)
    id' id' (const []) hstep
    (B := fun nodes ↦ nodes.length * (2 * nodes.length + 1))
    (by
      have hlen : PolyBounded (fun nodes : List ProtoNode ↦ (encProtoWitness nodes).length)
          List.length :=
        PolyBounded.of_forall_le 1 1 fun nodes ↦ by
          have h := length_le_length_encList encProtoNode nodes
          simpa using Nat.le_succ_of_le h
      exact hlen.mul ((PolyBounded.const 2 |>.mul hlen).add (.const 1)))
    fun nodes k hk ↦ ?_
  have hbd := protoDepths_bound (nodes.take k) [] (by simp)
  have hlen_fold : ((nodes.take k).foldl protoDepthStep []).length = (nodes.take k).length := by
    generalize nodes.take k = l
    have : ∀ init : List ℕ, (l.foldl protoDepthStep init).length = init.length + l.length := by
      intro init
      induction l generalizing init with
      | nil => simp
      | cons _ tl ih => simp [protoDepthStep, ih]; omega
    simpa using this []
  have htake : (nodes.take k).length ≤ nodes.length := (List.length_take_le k nodes).trans hk
  have hel : ∀ d ∈ (nodes.take k).foldl protoDepthStep [], (encUnary d).length ≤ nodes.length := by
    intro d hd
    simp only [encUnary_apply, List.length_replicate]
    have hd' : d ≤ (nodes.take k).length := by simpa using hbd d hd
    exact hd'.trans htake
  exact (length_encList_le encUnary _ hel).trans
    (Nat.mul_le_mul_right _ (hlen_fold.trans_le htake))

private theorem computableInPolyTime_checkCommProtocol :
    ComputableInPolyTime checkCommProtocol
      (encPair encCommMatrixInstance encProtoWitness) encBool := by
  have hx := fst encCommMatrixInstance encProtoWitness
  have hnodes := snd encCommMatrixInstance encProtoWitness
  have hguard : ComputableInPolyTime
      (fun p : CommMatrixInstance × List ProtoNode ↦
        decide (p.1.rows = 0) || decide (p.1.cols = 0))
      (encPair encCommMatrixInstance encProtoWitness) encBool :=
    bool_or' ((encCommMatrixInstance_rows_polyTime hx).decide_eq' (const 0))
      ((encCommMatrixInstance_cols_polyTime hx).decide_eq' (const 0))
  have hnonempty : ComputableInPolyTime
      (fun p : CommMatrixInstance × List ProtoNode ↦ decide (1 ≤ p.2.length))
      (encPair encCommMatrixInstance encProtoWitness) encBool :=
    unary_le.comp ((const 1).prod ((length_list encProtoNode).comp hnodes))
  have hdag : ComputableInPolyTime
      (fun p : CommMatrixInstance × List ProtoNode ↦
        p.2.zipIdx.all fun e ↦
          decide (e.1.1.1 < 2) || (decide (e.1.1.2.1 < e.2) && decide (e.1.1.2.2 < e.2)))
      (encPair encCommMatrixInstance encProtoWitness) encBool := by
    let ED := encPair (encPair encCommMatrixInstance encProtoWitness)
      (encPair encProtoNode encUnary)
    have ed : ComputableInPolyTime id ED ED := id'
    apply allWithInput ((zipIdx encProtoNode).comp hnodes)
    have htag := unary_lt.comp (ed.snd'.fst'.fst'.fst'.prod (const 2))
    have hc0 := unary_lt.comp (ed.snd'.fst'.fst'.snd'.fst'.prod ed.snd'.snd')
    have hc1 := unary_lt.comp (ed.snd'.fst'.fst'.snd'.snd'.prod ed.snd'.snd')
    exact bool_or' htag (bool_and' hc0 hc1)
  have hdepthOk : ComputableInPolyTime
      (fun p : CommMatrixInstance × List ProtoNode ↦
        decide ((protoDepths p.2).getD (p.2.length - 1) 0 ≤ p.1.k))
      (encPair encCommMatrixInstance encProtoWitness) encBool := by
    have hdlist := computableInPolyTime_protoDepths.comp hnodes
    have hidx := unary_sub' ((length_list encProtoNode).comp hnodes) (const 1)
    have hdroot := listGetDWithInput hdlist hidx 0
    exact binary_le.comp ((unary_to_binary.comp hdroot).prod (encCommMatrixInstance_k_polyTime hx))
  have hevalAll : ComputableInPolyTime
      (fun p : CommMatrixInstance × List ProtoNode ↦
        (List.range p.1.rows).all fun i ↦
          (List.range p.1.cols).all fun j ↦
            protoEval p.2 i j == matLookup p.1 i j)
      (encPair encCommMatrixInstance encProtoWitness) encBool := by
    let F1 := encPair (encPair encCommMatrixInstance encProtoWitness) encUnary
    have f1 : ComputableInPolyTime id F1 F1 := id'
    let Ctx := ((CommMatrixInstance × List ProtoNode) × ℕ) × ℕ
    let encCtx := encPair F1 encUnary
    have f2 : ComputableInPolyTime id encCtx encCtx := id'
    apply allWithInput (range.comp (encCommMatrixInstance_rows_polyTime hx))
    apply allWithInput (range.comp (encCommMatrixInstance_cols_polyTime f1.fst'.fst'))
    have hstepEval : ComputableInPolyTime
        (fun r : (Ctx × List Bool) × ProtoNode ↦
          protoEvalStep r.1.1.1.2 r.1.1.2 r.1.2 r.2)
        (encPair (encPair encCtx encBits) encProtoNode) encBits := by
      unfold protoEvalStep
      let ER := encPair (encPair encCtx encBits) encProtoNode
      have er : ComputableInPolyTime id ER ER := id'
      have hvals := er.fst'.snd'
      have hnd := er.snd'
      have hi := er.fst'.fst'.fst'.snd'
      have hj := er.fst'.fst'.snd'
      have htag := hnd.fst'.fst'
      have hc0 := bitsGetDWithInput hvals hnd.fst'.snd'.fst' false
      have hc1 := bitsGetDWithInput hvals hnd.fst'.snd'.snd' false
      have ha := bitsGetDWithInput hnd.snd'.fst' hi false
      have hb := bitsGetDWithInput hnd.snd'.snd' hj false
      have hbit :=
        (unary_beq htag (const 0)).ite (const false)
          ((unary_beq htag (const 1)).ite (const true)
            ((unary_beq htag (const 2)).ite (ha.ite hc1 hc0) (hb.ite hc1 hc0)))
      exact bitsAppend hvals (bitsCons hbit (const []))
    have hfold : ComputableInPolyTime
        (fun q : Ctx ↦ q.1.1.2.foldl (protoEvalStep q.1.2 q.2) [])
        encCtx encBits := by
      refine foldlWith_of_bounded_growth (encA := encProtoNode) (encL := encProtoWitness)
        (encB := encBits) (par := id) (list := fun q : Ctx ↦ q.1.1.2)
        (step := fun q acc nd ↦ protoEvalStep q.1.2 q.2 acc nd)
        id' f2.fst'.fst'.snd' (const []) hstepEval (growth := fun _ ↦ 1) (.const 1) ?_
      intro _ vals _ _
      simp [protoEvalStep]
    have hlastIdx := unary_sub' ((length_list encProtoNode).comp f2.fst'.fst'.snd') (const 1)
    have hpe := bitsGetDWithInput hfold hlastIdx false
    have hml := computableInPolyTime_matLookup.comp
      ((f2.fst'.fst'.fst'.prod f2.fst'.snd').prod f2.snd')
    exact ComputableInPolyTime.beq hpe hml
  unfold checkCommProtocol
  exact hguard.ite (const true) (bool_and' (bool_and' (bool_and' hnonempty hdag) hdepthOk) hevalAll)

private def serializeAux {rows cols : ℕ} (off : ℕ) :
    Protocol (Fin rows) (Fin cols) Bool → List ProtoNode
  | .output false => [((0, (0, 0)), ([], []))]
  | .output true => [((1, (0, 0)), ([], []))]
  | .alice send p₀ p₁ =>
    let L₀ := serializeAux off p₀
    let L₁ := serializeAux (off + L₀.length) p₁
    L₀ ++ L₁ ++
      [((2, (off + L₀.length - 1, off + L₀.length + L₁.length - 1)), (List.ofFn send, []))]
  | .bob send p₀ p₁ =>
    let L₀ := serializeAux off p₀
    let L₁ := serializeAux (off + L₀.length) p₁
    L₀ ++ L₁ ++
      [((3, (off + L₀.length - 1, off + L₀.length + L₁.length - 1)), ([], List.ofFn send))]

private theorem length_foldl_protoDepthStep (l : List ProtoNode) (init : List ℕ) :
    (l.foldl protoDepthStep init).length = init.length + l.length := by
  induction l generalizing init with
  | nil => simp
  | cons _ tl ih => simp [protoDepthStep, ih]; omega

private theorem prefix_foldl_protoDepthStep (l : List ProtoNode) (init : List ℕ)
    {k : ℕ} (hk : k < init.length) :
    (l.foldl protoDepthStep init).getD k 0 = init.getD k 0 := by
  induction l generalizing init with
  | nil => rfl
  | cons nd tl ih =>
    have hk' : k < (protoDepthStep init nd).length := by simp [protoDepthStep]; omega
    rw [List.foldl_cons, ih _ hk']
    simp [protoDepthStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private theorem length_foldl_protoEvalStep (i j : ℕ) (l : List ProtoNode) (init : List Bool) :
    (l.foldl (protoEvalStep i j) init).length = init.length + l.length := by
  induction l generalizing init with
  | nil => simp
  | cons _ tl ih => simp [protoEvalStep, ih]; omega

private theorem prefix_foldl_protoEvalStep (i j : ℕ) (l : List ProtoNode) (init : List Bool)
    {k : ℕ} (hk : k < init.length) :
    (l.foldl (protoEvalStep i j) init).getD k false = init.getD k false := by
  induction l generalizing init with
  | nil => rfl
  | cons nd tl ih =>
    have hk' : k < (protoEvalStep i j init nd).length := by simp [protoEvalStep]; omega
    rw [List.foldl_cons, ih _ hk']
    simp [protoEvalStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private theorem serializeAux_spec {rows cols : ℕ} (p : Protocol (Fin rows) (Fin cols) Bool) :
    ∀ (off : ℕ) (dInit : List ℕ), dInit.length = off →
      ∀ (i : Fin rows) (j : Fin cols) (vInit : List Bool), vInit.length = off →
      let L := serializeAux off p
      1 ≤ L.length ∧
      L.length + 1 = 2 * p.leafCount ∧
      (∀ (t : ℕ) (ht : t < L.length), (L[t]).1.1 < 2 ∨
        ((L[t]).1.2.1 < off + t ∧ (L[t]).1.2.2 < off + t)) ∧
      (∀ nd ∈ L, nd.1.1 ≤ 3 ∧ nd.1.2.1 < off + L.length ∧ nd.1.2.2 < off + L.length ∧
        nd.2.1.length ≤ rows ∧ nd.2.2.length ≤ cols) ∧
      (L.foldl protoDepthStep dInit).getD (off + L.length - 1) 0 = p.depth ∧
      (L.foldl (protoEvalStep i.val j.val) vInit).getD (off + L.length - 1) false = p.run i j := by
  induction p with
  | output z =>
    intro off dInit hdoff i j vInit hvoff
    cases z <;>
    · simp only [serializeAux, List.length_singleton, le_refl, Protocol.leafCount_output, true_and,
        List.foldl_cons, List.foldl_nil, protoDepthStep, protoEvalStep, Protocol.depth_output,
        Protocol.run_output]
      refine ⟨fun t ht ↦ Or.inl ?_, ?_, ?_, ?_⟩
      · have ht0 : t = 0 := by omega
        subst ht0; simp
      · intro nd hnd; simp only [List.mem_singleton] at hnd; subst hnd; simp
      · have hidx : off + 1 - 1 = dInit.length := by omega
        rw [hidx]; simp [List.getD_eq_getElem?_getD]
      · have hidx : off + 1 - 1 = vInit.length := by omega
        rw [hidx]; simp [List.getD_eq_getElem?_getD]
  | alice send p₀ p₁ ih₀ ih₁ =>
    intro off dInit hdoff i j vInit hvoff
    dsimp only [serializeAux]
    obtain ⟨h1₀, hlc₀, hdag₀, hbd₀, hd₀, hv₀⟩ := ih₀ off dInit hdoff i j vInit hvoff
    set L₀ := serializeAux off p₀
    set dMid := L₀.foldl protoDepthStep dInit
    set vMid := L₀.foldl (protoEvalStep i.val j.val) vInit
    have hdMid_len : dMid.length = off + L₀.length := by
      rw [length_foldl_protoDepthStep, hdoff]
    have hvMid_len : vMid.length = off + L₀.length := by
      rw [length_foldl_protoEvalStep, hvoff]
    obtain ⟨h1₁, hlc₁, hdag₁, hbd₁, hd₁, hv₁⟩ :=
      ih₁ (off + L₀.length) dMid hdMid_len i j vMid hvMid_len
    set L₁ := serializeAux (off + L₀.length) p₁
    set root : ProtoNode :=
      ((2, (off + L₀.length - 1, off + L₀.length + L₁.length - 1)), (List.ofFn send, []))
    have h01 : (L₀ ++ L₁).length = L₀.length + L₁.length := List.length_append
    have hlen : (L₀ ++ L₁ ++ [root]).length = L₀.length + L₁.length + 1 := by simp [Nat.add_assoc]
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlen, Protocol.leafCount_alice]; omega
    · intro t ht
      rw [hlen] at ht
      by_cases ht0 : t < L₀.length
      · have := hdag₀ t ht0
        simpa [List.getElem_append_left (by rw [h01]; omega : t < (L₀ ++ L₁).length),
          List.getElem_append_left ht0] using this
      · by_cases ht1 : t < L₀.length + L₁.length
        · have hsub : t - L₀.length < L₁.length := by omega
          have h1 := hdag₁ (t - L₀.length) hsub
          have hget : (L₀ ++ L₁ ++ [root])[t]'(by rw [hlen]; omega) = L₁[t - L₀.length] := by
            rw [List.getElem_append_left (by rw [h01]; omega : t < (L₀ ++ L₁).length),
              List.getElem_append_right (by omega)]
          rw [hget]
          rcases h1 with hlt | ⟨hc0, hc1⟩
          · exact Or.inl hlt
          · exact Or.inr ⟨by omega, by omega⟩
        · have hteq : t = L₀.length + L₁.length := by omega
          subst hteq
          have hget : (L₀ ++ L₁ ++ [root])[L₀.length + L₁.length]'(by rw [hlen]; omega) = root :=
            by simp
          rw [hget]; right; dsimp only [root]; omega
    · intro nd hnd
      simp only [List.mem_append, List.mem_singleton] at hnd
      rcases hnd with (h0 | h1) | rfl
      · obtain ⟨a, b, c, d, e⟩ := hbd₀ nd h0
        exact ⟨a, by rw [hlen]; omega, by rw [hlen]; omega, d, e⟩
      · obtain ⟨a, b, c, d, e⟩ := hbd₁ nd h1
        exact ⟨a, by rw [hlen]; omega, by rw [hlen]; omega, d, e⟩
      · simp only [root, hlen, List.length_ofFn, List.length_nil]
        exact ⟨by omega, by omega, by omega, le_rfl, Nat.zero_le _⟩
    · rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set dEnd := L₁.foldl protoDepthStep dMid
      have hdEnd_len : dEnd.length = off + L₀.length + L₁.length := by
        rw [length_foldl_protoDepthStep, hdMid_len, Nat.add_assoc]
      have hpref0 : dEnd.getD (off + L₀.length - 1) 0 = p₀.depth := by
        rw [prefix_foldl_protoDepthStep L₁ dMid (by omega)]
        exact hd₀
      have hidx : off + (L₀ ++ L₁ ++ [root]).length - 1 = dEnd.length := by rw [hlen]; omega
      have hlast : (protoDepthStep dEnd root).getD dEnd.length 0 =
          1 + max (dEnd.getD (off + L₀.length - 1) 0)
            (dEnd.getD (off + L₀.length + L₁.length - 1) 0) := by
        simp [protoDepthStep, root, List.getD_eq_getElem?_getD]
      rw [hidx, hlast, hpref0, hd₁, Protocol.depth_alice]
      omega
    · rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set vEnd := L₁.foldl (protoEvalStep i.val j.val) vMid
      have hvEnd_len : vEnd.length = off + L₀.length + L₁.length := by
        rw [length_foldl_protoEvalStep, hvMid_len, Nat.add_assoc]
      have hpref0 : vEnd.getD (off + L₀.length - 1) false = p₀.run i j := by
        rw [prefix_foldl_protoEvalStep i.val j.val L₁ vMid (by omega)]
        exact hv₀
      have hidx : off + (L₀ ++ L₁ ++ [root]).length - 1 = vEnd.length := by rw [hlen]; omega
      have hlast : (protoEvalStep i.val j.val vEnd root).getD vEnd.length false =
          (if send i then vEnd.getD (off + L₀.length + L₁.length - 1) false
           else vEnd.getD (off + L₀.length - 1) false) := by
        simp [protoEvalStep, root, List.getD_eq_getElem?_getD, i.isLt]
      rw [hidx, hlast, hpref0, hv₁, Protocol.run_alice]
      cases send i <;> rfl
  | bob send p₀ p₁ ih₀ ih₁ =>
    intro off dInit hdoff i j vInit hvoff
    dsimp only [serializeAux]
    obtain ⟨h1₀, hlc₀, hdag₀, hbd₀, hd₀, hv₀⟩ := ih₀ off dInit hdoff i j vInit hvoff
    set L₀ := serializeAux off p₀
    set dMid := L₀.foldl protoDepthStep dInit
    set vMid := L₀.foldl (protoEvalStep i.val j.val) vInit
    have hdMid_len : dMid.length = off + L₀.length := by
      rw [length_foldl_protoDepthStep, hdoff]
    have hvMid_len : vMid.length = off + L₀.length := by
      rw [length_foldl_protoEvalStep, hvoff]
    obtain ⟨h1₁, hlc₁, hdag₁, hbd₁, hd₁, hv₁⟩ :=
      ih₁ (off + L₀.length) dMid hdMid_len i j vMid hvMid_len
    set L₁ := serializeAux (off + L₀.length) p₁
    set root : ProtoNode :=
      ((3, (off + L₀.length - 1, off + L₀.length + L₁.length - 1)), ([], List.ofFn send))
    have h01 : (L₀ ++ L₁).length = L₀.length + L₁.length := List.length_append
    have hlen : (L₀ ++ L₁ ++ [root]).length = L₀.length + L₁.length + 1 := by simp [Nat.add_assoc]
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlen, Protocol.leafCount_bob]; omega
    · intro t ht
      rw [hlen] at ht
      by_cases ht0 : t < L₀.length
      · have := hdag₀ t ht0
        simpa [List.getElem_append_left (by rw [h01]; omega : t < (L₀ ++ L₁).length),
          List.getElem_append_left ht0] using this
      · by_cases ht1 : t < L₀.length + L₁.length
        · have hsub : t - L₀.length < L₁.length := by omega
          have h1 := hdag₁ (t - L₀.length) hsub
          have hget : (L₀ ++ L₁ ++ [root])[t]'(by rw [hlen]; omega) = L₁[t - L₀.length] := by
            rw [List.getElem_append_left (by rw [h01]; omega : t < (L₀ ++ L₁).length),
              List.getElem_append_right (by omega)]
          rw [hget]
          rcases h1 with hlt | ⟨hc0, hc1⟩
          · exact Or.inl hlt
          · exact Or.inr ⟨by omega, by omega⟩
        · have hteq : t = L₀.length + L₁.length := by omega
          subst hteq
          have hget : (L₀ ++ L₁ ++ [root])[L₀.length + L₁.length]'(by rw [hlen]; omega) = root :=
            by simp
          rw [hget]; right; dsimp only [root]; omega
    · intro nd hnd
      simp only [List.mem_append, List.mem_singleton] at hnd
      rcases hnd with (h0 | h1) | rfl
      · obtain ⟨a, b, c, d, e⟩ := hbd₀ nd h0
        exact ⟨a, by rw [hlen]; omega, by rw [hlen]; omega, d, e⟩
      · obtain ⟨a, b, c, d, e⟩ := hbd₁ nd h1
        exact ⟨a, by rw [hlen]; omega, by rw [hlen]; omega, d, e⟩
      · simp only [root, hlen, List.length_ofFn, List.length_nil]
        exact ⟨by omega, by omega, by omega, Nat.zero_le _, le_rfl⟩
    · rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set dEnd := L₁.foldl protoDepthStep dMid
      have hdEnd_len : dEnd.length = off + L₀.length + L₁.length := by
        rw [length_foldl_protoDepthStep, hdMid_len, Nat.add_assoc]
      have hpref0 : dEnd.getD (off + L₀.length - 1) 0 = p₀.depth := by
        rw [prefix_foldl_protoDepthStep L₁ dMid (by omega)]
        exact hd₀
      have hidx : off + (L₀ ++ L₁ ++ [root]).length - 1 = dEnd.length := by rw [hlen]; omega
      have hlast : (protoDepthStep dEnd root).getD dEnd.length 0 =
          1 + max (dEnd.getD (off + L₀.length - 1) 0)
            (dEnd.getD (off + L₀.length + L₁.length - 1) 0) := by
        simp [protoDepthStep, root, List.getD_eq_getElem?_getD]
      rw [hidx, hlast, hpref0, hd₁, Protocol.depth_bob]
      omega
    · rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set vEnd := L₁.foldl (protoEvalStep i.val j.val) vMid
      have hvEnd_len : vEnd.length = off + L₀.length + L₁.length := by
        rw [length_foldl_protoEvalStep, hvMid_len, Nat.add_assoc]
      have hpref0 : vEnd.getD (off + L₀.length - 1) false = p₀.run i j := by
        rw [prefix_foldl_protoEvalStep i.val j.val L₁ vMid (by omega)]
        exact hv₀
      have hidx : off + (L₀ ++ L₁ ++ [root]).length - 1 = vEnd.length := by rw [hlen]; omega
      have hlast : (protoEvalStep i.val j.val vEnd root).getD vEnd.length false =
          (if send j then vEnd.getD (off + L₀.length + L₁.length - 1) false
           else vEnd.getD (off + L₀.length - 1) false) := by
        simp [protoEvalStep, root, List.getD_eq_getElem?_getD, j.isLt]
      rw [hidx, hlast, hpref0, hv₁, Protocol.run_bob]
      cases send j <;> rfl

/-- **`CommComplexity ∈ NP` (`main.tex:35`):** deciding `CC(f) ≤ k` belongs to `NP`. -/
public theorem CommComplexity_mem_NP :
    CommComplexity ∈ NP encCommMatrixInstance := by
  let poly : Polynomial ℕ :=
    50 * Polynomial.X ^ 4 + 20 * Polynomial.X ^ 3 + 90 * Polynomial.X ^ 2 + 5
  refine mem_NP_of_check decProtoWitness computableInPolyTime_checkCommProtocol
    (p := poly) (fun x nodes hchk ↦ ?_) (fun x hx ↦ ?_)
  · unfold checkCommProtocol at hchk
    dsimp only at hchk
    split_ifs at hchk with hzero
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hzero
      refine Protocol.ecomplexityFun_le_iff.mpr ⟨.output false, ?_, by simp⟩
      funext i j
      rcases hzero with hr0 | hc0
      · exact absurd i.isLt (by omega)
      · exact absurd j.isLt (by omega)
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hzero
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        beq_iff_eq] at hchk
      obtain ⟨⟨⟨hne, hdag⟩, hdle⟩, heval⟩ := hchk
      have hdag_idx : ∀ (t : ℕ) (ht : t < nodes.length),
          nodes[t].1.1 < 2 ∨ (nodes[t].1.2.1 < t ∧ nodes[t].1.2.2 < t) := by
        intro t ht
        have hm : (nodes[t], t) ∈ nodes.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [ht])
        simpa [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hdag _ hm
      have hbuild : ∀ (t : ℕ) (ht : t < nodes.length),
          ∃ q : Protocol (Fin x.rows) (Fin x.cols) Bool,
            q.depth = (protoDepths nodes).getD t 0 ∧
            ∀ (i : Fin x.rows) (j : Fin x.cols),
              q.run i j = (nodes.foldl (protoEvalStep i.val j.val) []).getD t false := by
        intro t
        induction t using Nat.strong_induction_on with
        | _ t ih =>
          intro ht
          have hsplit : nodes = nodes.take t ++ nodes[t] :: nodes.drop (t + 1) := by
            conv_lhs => rw [← List.take_append_drop t nodes, List.drop_eq_getElem_cons ht]
          have hd_step : ∀ {k : ℕ}, k < t →
              ((nodes.take t).foldl protoDepthStep []).getD k 0 =
                (protoDepths nodes).getD k 0 := by
            intro k hkt
            have hpfx : ((nodes.take t).foldl protoDepthStep []).length = t := by
              simp [length_foldl_protoDepthStep, List.length_take, Nat.min_eq_left ht.le]
            conv_rhs =>
              unfold protoDepths
              rw [hsplit, List.foldl_append]
            exact (prefix_foldl_protoDepthStep _ _ (by omega)).symm
          have hv_step : ∀ (i : Fin x.rows) (j : Fin x.cols) {k : ℕ}, k < t →
              ((nodes.take t).foldl (protoEvalStep i.val j.val) []).getD k false =
                (nodes.foldl (protoEvalStep i.val j.val) []).getD k false := by
            intro i j k hkt
            have hpfx : ((nodes.take t).foldl (protoEvalStep i.val j.val) []).length = t := by
              simp [length_foldl_protoEvalStep, List.length_take, Nat.min_eq_left ht.le]
            conv_rhs =>
              rw [hsplit, List.foldl_append]
            exact (prefix_foldl_protoEvalStep _ _ _ _ (by omega)).symm
          have hd_at_t : (protoDepths nodes).getD t 0 =
              (let pfx := (nodes.take t).foldl protoDepthStep []
               if nodes[t].1.1 < 2 then 0
               else 1 + max (pfx.getD nodes[t].1.2.1 0) (pfx.getD nodes[t].1.2.2 0)) := by
            have hpfx : ((nodes.take t).foldl protoDepthStep []).length = t := by
              simp [length_foldl_protoDepthStep, List.length_take, Nat.min_eq_left ht.le]
            conv_lhs =>
              unfold protoDepths
              rw [hsplit, List.foldl_append, List.foldl_cons]
            rw [prefix_foldl_protoDepthStep _ _ (by simp [protoDepthStep, hpfx])]
            simp [protoDepthStep, List.getD_eq_getElem?_getD, hpfx]
          have hv_at_t : ∀ (i : Fin x.rows) (j : Fin x.cols),
              (nodes.foldl (protoEvalStep i.val j.val) []).getD t false =
                (let pfx := (nodes.take t).foldl (protoEvalStep i.val j.val) []
                 if nodes[t].1.1 == 0 then false
                 else if nodes[t].1.1 == 1 then true
                 else if nodes[t].1.1 == 2 then
                   if nodes[t].2.1.getD i.val false then pfx.getD nodes[t].1.2.2 false
                   else pfx.getD nodes[t].1.2.1 false
                 else
                   if nodes[t].2.2.getD j.val false then pfx.getD nodes[t].1.2.2 false
                   else pfx.getD nodes[t].1.2.1 false) := by
            intro i j
            have hpfx : ((nodes.take t).foldl (protoEvalStep i.val j.val) []).length = t := by
              simp [length_foldl_protoEvalStep, List.length_take, Nat.min_eq_left ht.le]
            conv_lhs =>
              rw [hsplit, List.foldl_append, List.foldl_cons]
            rw [prefix_foldl_protoEvalStep _ _ _ _ (by simp [protoEvalStep, hpfx])]
            simp [protoEvalStep, List.getD_eq_getElem?_getD, hpfx]
          rcases hdag_idx t ht with hleaf | ⟨hc0, hc1⟩
          · by_cases h0 : nodes[t].1.1 = 0
            · refine ⟨.output false, by rw [hd_at_t]; simp [hleaf], fun i j ↦ ?_⟩
              rw [hv_at_t i j]; simp [h0]
            · have h1 : nodes[t].1.1 = 1 := by omega
              refine ⟨.output true, by rw [hd_at_t]; simp [hleaf], fun i j ↦ ?_⟩
              rw [hv_at_t i j]; simp [h1]
          · obtain ⟨q₀, hqd₀, hqr₀⟩ := ih _ hc0 (hc0.trans ht)
            obtain ⟨q₁, hqd₁, hqr₁⟩ := ih _ hc1 (hc1.trans ht)
            by_cases hlt2 : nodes[t].1.1 < 2
            · by_cases h0 : nodes[t].1.1 = 0
              · refine ⟨.output false, by rw [hd_at_t]; simp [hlt2], fun i j ↦ ?_⟩
                rw [hv_at_t i j]; simp [h0]
              · have h1 : nodes[t].1.1 = 1 := by omega
                refine ⟨.output true, by rw [hd_at_t]; simp [hlt2], fun i j ↦ ?_⟩
                rw [hv_at_t i j]; simp [h1]
            · by_cases h2 : nodes[t].1.1 = 2
              · refine ⟨.alice (fun i ↦ nodes[t].2.1.getD i.val false) q₀ q₁, ?_, fun i j ↦ ?_⟩
                · rw [hd_at_t]
                  simp only [hlt2, ↓reduceIte, hd_step hc0, hd_step hc1, Protocol.depth_alice,
                    hqd₀, hqd₁]
                  omega
                · rw [hv_at_t i j]
                  simp only [h2, beq_self_eq_true, ↓reduceIte,
                    hv_step i j hc0, hv_step i j hc1, Protocol.run_alice, ← hqr₀ i j, ← hqr₁ i j]
                  cases nodes[t].2.1.getD i.val false <;> rfl
              · have hne0 : (nodes[t].1.1 == 0) = false := beq_false_of_ne (by omega)
                have hne1 : (nodes[t].1.1 == 1) = false := beq_false_of_ne (by omega)
                have hne2 : (nodes[t].1.1 == 2) = false := beq_false_of_ne h2
                refine ⟨.bob (fun j ↦ nodes[t].2.2.getD j.val false) q₀ q₁, ?_, fun i j ↦ ?_⟩
                · rw [hd_at_t]
                  simp only [hlt2, ↓reduceIte, hd_step hc0, hd_step hc1, Protocol.depth_bob,
                    hqd₀, hqd₁]
                  omega
                · rw [hv_at_t i j]
                  simp only [hne0, hne1, hne2, Bool.false_eq_true, ↓reduceIte,
                    hv_step i j hc0, hv_step i j hc1, Protocol.run_bob, ← hqr₀ i j, ← hqr₁ i j]
                  cases nodes[t].2.2.getD j.val false <;> rfl
      obtain ⟨q, hqd, hqr⟩ := hbuild (nodes.length - 1) (by omega)
      refine Protocol.ecomplexityFun_le_iff.mpr ⟨q, ?_, hqd.trans_le hdle⟩
      funext i j
      rw [hqr i j, ← protoEval, heval i.val i.isLt j.val j.isLt, matLookup_eq]
  · by_cases hzero : x.rows = 0 ∨ x.cols = 0
    · refine ⟨[], ?_, ?_⟩
      · unfold checkCommProtocol; dsimp only
        rcases hzero with h | h <;> simp [h]
      · simp [encProtoWitness, poly]
    · push Not at hzero
      have hr : 0 < x.rows := Nat.pos_of_ne_zero hzero.1
      have hc : 0 < x.cols := Nat.pos_of_ne_zero hzero.2
      have hx' : communicationComplexity x.matrix ≤ (x.k : ℕ) := mem_CommComplexity_iff.mp hx
      obtain ⟨p₀, hp₀_run, hp₀_d⟩ := Protocol.ecomplexityFun_le_iff.mp hx'
      obtain ⟨p, hp_run, hp_d, hp_leaf⟩ := exists_pruned_protocol hr hc p₀
      have hspec_base := serializeAux_spec p 0 [] rfl ⟨0, hr⟩ ⟨0, hc⟩ [] rfl
      obtain ⟨hlen1, hlen_lc, hdag, hbd, hd_eq, _⟩ := hspec_base
      set nodes := serializeAux 0 p
      refine ⟨nodes, ?_, ?_⟩
      · unfold checkCommProtocol; dsimp only
        have hnotz : (decide (x.rows = 0) || decide (x.cols = 0)) = false := by
          simp [hzero.1, hzero.2]
        rw [hnotz]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, List.mem_range, beq_iff_eq]
        refine ⟨⟨⟨hlen1, ?_⟩, ?_⟩, ?_⟩
        · intro e he
          obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp he)
          rw [← heq]
          simpa [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hdag e.2 hlt
        · simpa [protoDepths, nodes] using hd_eq.trans_le (hp_d.trans hp₀_d)
        · intro i hi j hj
          have hev := (serializeAux_spec p 0 [] rfl ⟨i, hi⟩ ⟨j, hj⟩ [] rfl).2.2.2.2.2
          simp only [Nat.zero_add] at hev
          rw [protoEval, hev, hp_run, hp₀_run]
          exact (matLookup_eq x ⟨i, hi⟩ ⟨j, hj⟩).symm
      · generalize hL_eq : (encCommMatrixInstance x).length = L
        have hrowsL : x.rows ≤ L := by
          have h := encCommMatrixInstance_rows_length_le x
          rwa [encUnary_apply, List.length_replicate, hL_eq] at h
        have hcolsL : x.cols ≤ L := by
          have h := encCommMatrixInstance_cols_length_le x
          rwa [encUnary_apply, List.length_replicate, hL_eq] at h
        generalize hM_eq : L * L = M
        have hN_le : nodes.length ≤ 2 * M := by
          have h1 : nodes.length ≤ 2 * (x.rows * x.cols) := by omega
          have h2 : x.rows * x.cols ≤ M := hM_eq ▸ Nat.mul_le_mul hrowsL hcolsL
          omega
        have hnode_len : ∀ nd ∈ nodes, (encProtoNode nd).length ≤ 12 * M + 3 * L + 20 := by
          intro nd hnd
          obtain ⟨htag, hc0, hc1, ha, hb⟩ := hbd nd hnd
          simp only [Nat.zero_add] at hc0 hc1
          simp only [encProtoNode, length_encPair, encUnary_apply, List.length_replicate,
            encBits_apply]
          omega
        have hlist := length_encList_le encProtoNode nodes hnode_len
        have hpoly : poly.eval L = 50 * L ^ 4 + 20 * L ^ 3 + 90 * L ^ 2 + 5 := by simp [poly]
        rw [hpoly]
        have hmul_step : nodes.length * (2 * (12 * M + 3 * L + 20) + 1) ≤
            (2 * M) * (24 * M + 6 * L + 41) := Nat.mul_le_mul hN_le (by omega)
        subst hM_eq
        have hexpand : (2 * (L * L)) * (24 * (L * L) + 6 * L + 41) =
            48 * L ^ 4 + 12 * L ^ 3 + 82 * L ^ 2 := by ring
        have hdom : 48 * L ^ 4 + 12 * L ^ 3 + 82 * L ^ 2 ≤
            50 * L ^ 4 + 20 * L ^ 3 + 90 * L ^ 2 + 5 := by
          generalize L ^ 4 = A, L ^ 3 = B, L ^ 2 = C
          omega
        exact hlist.trans (hmul_step.trans (hexpand.le.trans hdom))

end Papers.arxiv_2507_10426
