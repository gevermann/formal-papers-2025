module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Caravelli and Jean-Charles Delvenne, "Analog and Symbolic Computation through the
Koopman Framework", arXiv:2510.05863 (v1), https://arxiv.org/abs/2510.05863, J. Phys. Complex.
7 025012 (2026). Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_05863.CantorObservables

import Mathlib.Data.List.GetD

/-!
# Pour-El–Richards Computability Equivalence for Symbolic Koopman Operators

This module establishes the equivalence between Type-2 symbolic computability of continuous maps
$F : (\mathbb{N} \to \mathrm{Bool}) \to (\mathbb{N} \to \mathrm{Bool})$ on Cantor space and
Pour-El–Richards operator computability of the induced Koopman operator
$\mathcal{K}_F : C(\mathbb{N} \to \mathrm{Bool}, \mathbb{C}) \to_L
C(\mathbb{N} \to \mathrm{Bool}, \mathbb{C})$ with respect to the piecewise-constant
Gaussian-rational observable family `cantorObs` from Sections 2.3, 3, and 4 of Caravelli–Delvenne
(`arXiv:2510.05863v1`):

1. **Forward direction (`exists_computable_koopman_code_of_isComputableSymbolicMap`,
   `IsComputableSymbolicMap.isComputableOperator`)**: if $F$ is realized everywhere by a
   computable prefix-monotone binary word machine, Cantor compactness and unbounded search yield a
   total computable index map `koopCode : ℕ → ℕ` satisfying
   `cantorObs (koopCode k) = koopmanCLM F (cantorObs k)`, hence Pour-El–Richards computability of
   `koopmanCLM F` and recursive enumerability of `KoopmanHaltingProblem F cantorObs`.
2. **Converse and exact equivalence (`isComputableSymbolicMap_of_isComputableOperator`,
   `isComputableSymbolicMap_iff_isComputableOperator`,
   `exists_computable_koopman_code_of_isComputableOperator`)**: conversely, if `koopmanCLM F` is
   Pour-El–Richards computable with respect to `cantorObs`, uniform computable approximation of
   $\mathcal{K}_F(\mathbf{1}_{x_i = \mathrm{true}})$ to accuracy $2^{-2} = 1/4$ recovers each
   output bit $(F(x))_i$ from a bounded prefix of $x$, assembling into a computable
   prefix-monotone word machine realizing $F$.
3. **Concrete symbolic systems (`shiftCantorMap`, `flipAtCantorMap`)**: instantiates Type-2
   computability and Koopman operator computability on the one-sided shift and coordinate-flip
   maps on `ℕ → Bool`.

## Main declarations

- `Papers.arxiv_2510_05863.IsComputableSymbolicMap`,
  `Papers.arxiv_2510_05863.isComputableSymbolicMap_def`,
  `Papers.arxiv_2510_05863.isComputableSymbolicMap_iff`.
- `Papers.arxiv_2510_05863.exists_computable_koopman_code_of_isComputableSymbolicMap`,
  `Papers.arxiv_2510_05863.isComputableOperator_koopmanCLM_of_computable_code`,
  `Papers.arxiv_2510_05863.IsComputableSymbolicMap.isComputableOperator`,
  `Papers.arxiv_2510_05863.IsComputableSymbolicMap.rePred_koopmanHaltingProblem_cantorObs`.
- `Papers.arxiv_2510_05863.isComputableSymbolicMap_of_isComputableOperator`,
  `Papers.arxiv_2510_05863.isComputableSymbolicMap_iff_isComputableOperator`,
  `Papers.arxiv_2510_05863.exists_computable_koopman_code_of_isComputableOperator`.
- `Papers.arxiv_2510_05863.shiftCantorMap`,
  `Papers.arxiv_2510_05863.isComputableSymbolicMap_shiftCantorMap`,
  `Papers.arxiv_2510_05863.isComputableOperator_koopmanCLM_shiftCantorMap`,
  `Papers.arxiv_2510_05863.flipAtCantorMap`,
  `Papers.arxiv_2510_05863.isComputableSymbolicMap_flipAtCantorMap`,
  `Papers.arxiv_2510_05863.isComputableOperator_koopmanCLM_flipAtCantorMap`.

## Source correspondence

- `main2.tex` (`arXiv:2510.05863v1`), Section 2.3, Section 3, and
  Section 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_05863

open scoped Topology BigOperators
open Computability Weihrauch Filter Set Function

/-! ### 1. Pour-El–Richards computability of symbolic Koopman operators -/

section SymbolicKoopman

private lemma primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

private lemma primrec_list_all_id : Primrec (fun l : List Bool ↦ l.all id) := by
  refine (Primrec.list_foldr (α := List Bool) (β := Bool) (σ := Bool) Primrec.id
    (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun l ↦ ?_
  dsimp only [id_eq]; induction l with | nil => rfl | cons b l ih => simp [ih]

private lemma computable_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β → Bool} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ (f a).all (g a) :=
  (primrec_list_all_id.to_comp.comp (Computable.list_map hf hg)).of_eq fun _ ↦ by
    simp [List.all_map]

/-- A continuous symbolic map $F \in C(\mathbb{N} \to \mathrm{Bool}, \mathbb{N} \to \mathrm{Bool})$
is *Type-2 computable* if it is realized everywhere by a computable prefix-monotone word machine. -/
def IsComputableSymbolicMap (F : C(ℕ → Bool, ℕ → Bool)) : Prop :=
  ∃ M : List Bool → List Bool, Computable M ∧ IsPrefixMonotone M ∧
    ∀ x : ℕ → Bool, (F : (ℕ → Bool) → (ℕ → Bool)) x ∈ evalWordMachine M x

/-- Definitional equality for `IsComputableSymbolicMap`. -/
theorem isComputableSymbolicMap_def (F : C(ℕ → Bool, ℕ → Bool)) :
    IsComputableSymbolicMap F =
      ∃ M : List Bool → List Bool, Computable M ∧ IsPrefixMonotone M ∧
        ∀ x : ℕ → Bool, (F : (ℕ → Bool) → (ℕ → Bool)) x ∈ evalWordMachine M x := by rfl

/-- Unfolded characterization of `IsComputableSymbolicMap`. -/
@[simp, grind =] theorem isComputableSymbolicMap_iff {F : C(ℕ → Bool, ℕ → Bool)} :
    IsComputableSymbolicMap F ↔
      ∃ M : List Bool → List Bool, Computable M ∧ IsPrefixMonotone M ∧
        ∀ x : ℕ → Bool, (F : (ℕ → Bool) → (ℕ → Bool)) x ∈ evalWordMachine M x := Iff.rfl

/-- For any Type-2 computable symbolic map $F$ on `ℕ → Bool`, `koopmanCLM F` acts via a total
computable index map `koopCode : ℕ → ℕ` on `cantorObs`. -/
theorem exists_computable_koopman_code_of_isComputableSymbolicMap
    {F : C(ℕ → Bool, ℕ → Bool)} (hF : IsComputableSymbolicMap F) :
    ∃ koopCode : ℕ → ℕ, Computable koopCode ∧
      ∀ k : ℕ, cantorObs (koopCode k) = koopmanCLM F (cantorObs k) := by
  obtain ⟨M, hM_comp, hM_mono, hM_eval⟩ := hF
  let depthReady : ℕ → ℕ → Bool := fun ℓ D ↦
    (allBinaryWords D).all fun w ↦ decide (ℓ ≤ (M w).length)
  have hready_comp : Computable₂ depthReady := Computable₂.mk
    ((computable_list_all (primrec_allBinaryWords.to_comp.comp Computable.snd)
      (Primrec.nat_le.decide.to_comp.comp (Computable.fst.comp Computable.fst)
        (Computable.list_length.comp (hM_comp.comp Computable.snd))).to₂).of_eq fun _ ↦ rfl)
  have hex_depth : ∀ ℓ : ℕ, ∃ D : ℕ, depthReady ℓ D = true := fun ℓ ↦ by
    have hpt : ∀ x : ℕ → Bool, ∃ d : ℕ, ℓ ≤ (M (prefixWord x d)).length := fun x ↦ by
      obtain ⟨d, hd⟩ := (hM_mono.mem_evalWordMachine_iff.mp (hM_eval x)).1 ℓ; exact ⟨d, hd.le⟩
    choose r hr using hpt
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun x : ℕ → Bool ↦ PiNat.cylinder x (r x))
      (fun x ↦ PiNat.isOpen_cylinder (fun _ ↦ Bool) x (r x))
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, PiNat.self_mem_cylinder x (r x)⟩)
    refine ⟨t.sup r, List.all_eq_true.mpr fun w hw ↦ decide_eq_true ?_⟩
    let x : ℕ → Bool := PiNat.prependWord w fun _ ↦ false
    obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    have hpfx_xw : prefixWord x w.length = w :=
      ((mem_wordCylinder_iff_isPrefix_prefixWord.mp
        (PiNat.prependWord_mem_wordCylinder w _)).eq_of_length_le (by simp)).symm
    have hpre : prefixWord z (r z) <+: w := by
      rw [prefixWord_eq_iff_cylinder.mpr hxz, ← hpfx_xw]
      exact prefixWord_isPrefix_iff.mpr ((mem_allBinaryWords_iff.mp hw) ▸ Finset.le_sup hzt)
    exact (hr z).trans (isPrefixMonotone_iff.mp hM_mono hpre).length_le
  let optD : ℕ → ℕ → Option ℕ := fun ℓ D ↦ bif depthReady ℓ D then some D else none
  have hopt_comp : Computable₂ optD :=
    (Computable.cond hready_comp (Computable.option_some.comp Computable.snd)
      (Computable.const none)).to₂
  have hdom : ∀ ℓ : ℕ, (Nat.rfindOpt (optD ℓ)).Dom := fun ℓ ↦ by
    obtain ⟨D, hD⟩ := hex_depth ℓ; exact Nat.rfindOpt_dom.mpr ⟨D, D, by simp [optD, hD]⟩
  let inputDepth : ℕ → ℕ := fun ℓ ↦ (Nat.rfindOpt (optD ℓ)).get (hdom ℓ)
  have hinput_comp : Computable inputDepth :=
    (Partrec.rfindOpt hopt_comp).of_eq_tot fun ℓ ↦ Part.get_mem (hdom ℓ)
  have hinput_spec : ∀ (ℓ : ℕ) {w : List Bool}, w.length = inputDepth ℓ →
      ℓ ≤ (M w).length := fun ℓ w hw ↦ by
    obtain ⟨D', hD'⟩ := Nat.rfindOpt_spec (Part.get_mem (hdom ℓ))
    dsimp only [optD] at hD'
    cases h : depthReady ℓ D'
    · simp [h] at hD'
    · rw [h, Bool.cond_true, Option.mem_some_iff] at hD'
      exact of_decide_eq_true (List.all_eq_true.mp h w (mem_allBinaryWords_iff.mpr (hD' ▸ hw)))
  let koopCode : ℕ → ℕ := fun k ↦
    let ℓ := cantorObsDepth k; let D := inputDepth ℓ
    encodeCantorObs D ((List.range (2 ^ D)).map fun j ↦
      (cantorObsTable k).getD (wordPrefixIndex ((M (wordOfPrefixIndex D j)).take ℓ)) 0)
  have hD_comp : Computable fun k : ℕ ↦ inputDepth (cantorObsDepth k) :=
    hinput_comp.comp computable_cantorObsDepth
  have hrange_comp := Primrec.list_range.to_comp.comp
    (primrec_nat_pow.to_comp.comp (Computable.const 2) hD_comp)
  have hcell_comp : Computable₂ fun k j : ℕ ↦
      (cantorObsTable k).getD (wordPrefixIndex
        ((M (wordOfPrefixIndex (inputDepth (cantorObsDepth k)) j)).take (cantorObsDepth k))) 0 := by
    have htake := Primrec.list_take.to_comp.comp
      (computable_cantorObsDepth.comp (@Computable.fst ℕ ℕ _ _))
      (hM_comp.comp (primrec_wordOfPrefixIndex.to_comp.comp
        (hD_comp.comp Computable.fst) Computable.snd))
    exact Computable₂.mk (((Primrec.list_getD (0 : ℚ × ℚ)).to_comp.comp
      (primrec_cantorObsTable.to_comp.comp Computable.fst)
      (primrec_wordPrefixIndex.to_comp.comp htake)).of_eq fun _ ↦ rfl)
  refine ⟨koopCode, (computable_encodeCantorObs.comp hD_comp
    (Computable.list_map hrange_comp hcell_comp)).of_eq fun _ ↦ rfl,
    fun k ↦ ContinuousMap.ext fun x ↦ ?_⟩
  set ℓ := cantorObsDepth k; set D := inputDepth ℓ
  have hj : prefixIndex D x < 2 ^ D := prefixIndex_lt_two_pow D x
  have hw_eq : wordOfPrefixIndex D (prefixIndex D x) = prefixWord x D := by
    rw [prefixIndex_eq_wordPrefixIndex]
    simpa using wordOfPrefixIndex_wordPrefixIndex (prefixWord x D)
  have hpfx_Fx : prefixIndex ℓ (F x) = wordPrefixIndex ((M (prefixWord x D)).take ℓ) :=
    prefixIndex_eq_wordPrefixIndex_take (hinput_spec ℓ (length_prefixWord x D))
      ((hM_mono.mem_evalWordMachine_iff.mp (hM_eval x)).2 D)
  dsimp only [koopCode]
  rw [cantorObs_encodeCantorObs_apply, List.getD_eq_getElem _ _ (by simpa using hj),
    List.getElem_map, List.getElem_range, hw_eq, ← hpfx_Fx, koopmanCLM_apply, cantorObs_apply_def]

/-- Any continuous map $F$ whose Koopman operator acts via a computable index map on `cantorObs`
satisfies `IsComputableOperator cantorObs (koopmanCLM F)`. -/
theorem isComputableOperator_koopmanCLM_of_computable_code (F : C(ℕ → Bool, ℕ → Bool))
    {koopCode : ℕ → ℕ} (hcomp : Computable koopCode)
    (hspec : ∀ k : ℕ, cantorObs (koopCode k) = koopmanCLM F (cantorObs k)) :
    IsComputableOperator cantorObs (koopmanCLM F) := by
  let Φ : (ℕ → ℕ) →. (ℕ → ℕ) := fun p ↦ Part.some fun n ↦ koopCode (p n)
  have hΦ : IsType2Computable Φ :=
    IsType2Computable.of_req_out (req := fun _ m ↦ m + 1) (out := fun w m ↦ koopCode (w.getD m 0))
      (Computable.succ.comp Computable.snd).to₂
      (hcomp.comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst Computable.snd)).to₂
      (fun _ _ _ _ _ ↦ rfl)
      (fun u v m huv hle ↦ by
        have := huv.length_le
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
          huv.getElem (by omega)])
      (fun p m ↦ ⟨m + 1, le_rfl, by rw [getD_prefixWord p (by omega) 0]⟩)
  refine ⟨Φ, hΦ, fun k h hk ↦ ⟨fun n ↦ koopCode (k n), Part.mem_some _, fun n ↦ ?_⟩⟩
  calc ‖cantorObs (koopCode (k n)) - koopmanCLM F h‖
      = ‖koopmanCLM F (cantorObs (k n) - h)‖ := by rw [hspec (k n), map_sub]
    _ ≤ ‖koopmanCLM F‖ * ‖cantorObs (k n) - h‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖cantorObs (k n) - h‖ :=
        mul_le_mul_of_nonneg_right (norm_koopmanCLM_le_one F) (norm_nonneg _)
    _ = ‖cantorObs (k n) - h‖ := one_mul _
    _ ≤ (2 : ℝ) ^ (-(n : ℤ)) := hk n

/-- Every Type-2 computable continuous symbolic map $F$ on Cantor space has a Pour-El–Richards
computable Koopman operator `IsComputableOperator cantorObs (koopmanCLM F)`. -/
theorem IsComputableSymbolicMap.isComputableOperator
    {F : C(ℕ → Bool, ℕ → Bool)} (hF : IsComputableSymbolicMap F) :
    IsComputableOperator cantorObs (koopmanCLM F) := by
  obtain ⟨koopCode, hcomp, hspec⟩ := exists_computable_koopman_code_of_isComputableSymbolicMap hF
  exact isComputableOperator_koopmanCLM_of_computable_code F hcomp hspec

/-- For every Type-2 computable symbolic map $F$, `KoopmanHaltingProblem F cantorObs` is
recursively enumerable (`REPred`). -/
theorem IsComputableSymbolicMap.rePred_koopmanHaltingProblem_cantorObs
    {F : C(ℕ → Bool, ℕ → Bool)} (hF : IsComputableSymbolicMap F) :
    REPred (KoopmanHaltingProblem F cantorObs) := by
  rw [← cantorEffectiveAlgebra_obs]
  exact rePred_koopmanHaltingProblem F cantorEffectiveAlgebra
    (cantorEffectiveAlgebra_obs.symm ▸ hF.isComputableOperator)

/-! ### 2. Converse: Koopman computability implies Type-2 symbolic computability -/

private def bitObsCode (i : ℕ) : ℕ :=
  encodeCantorObs (i + 1)
    ((List.range (2 ^ (i + 1))).map fun j ↦ bif decide (j % 2 = 1) then (1, 0) else 0)

private lemma primrec_bitObsCode : Primrec bitObsCode := by
  have hrange : Primrec fun i : ℕ ↦ List.range (2 ^ (i + 1)) :=
    Primrec.list_range.comp (primrec_nat_pow.comp (Primrec.const 2) Primrec.succ)
  have hcell : Primrec₂ fun (_i j : ℕ) ↦
      bif decide (j % 2 = 1) then ((1, 0) : ℚ × ℚ) else 0 :=
    Primrec₂.mk (Primrec.cond
      (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
        (Primrec.const 1))
      (Primrec.const ((1, 0) : ℚ × ℚ)) (Primrec.const (0 : ℚ × ℚ)))
  exact (primrec_encodeCantorObs.comp Primrec.succ (Primrec.list_map hrange hcell)).of_eq
    fun _ ↦ rfl

private lemma cantorObs_bitObsCode_apply (i : ℕ) (x : ℕ → Bool) :
    cantorObs (bitObsCode i) x = if x i = true then 1 else 0 := by
  dsimp only [bitObsCode]
  have hj : prefixIndex (i + 1) x < 2 ^ (i + 1) := prefixIndex_lt_two_pow (i + 1) x
  rw [cantorObs_encodeCantorObs_apply, List.getD_eq_getElem _ _ (by simpa using hj),
    List.getElem_map, List.getElem_range, prefixIndex_succ]
  cases x i
  · simp [Nat.mul_mod_right]
  · simp [show (2 * prefixIndex i x + 1) % 2 = 1 by omega]

/-- Converse to `IsComputableSymbolicMap.isComputableOperator`: every continuous map
$F \in C(\mathbb{N} \to \mathrm{Bool}, \mathbb{N} \to \mathrm{Bool})$ whose Koopman operator
`koopmanCLM F` is Pour-El–Richards computable with respect to `cantorObs` is Type-2 computable
(`IsComputableSymbolicMap F`). -/
theorem isComputableSymbolicMap_of_isComputableOperator
    {F : C(ℕ → Bool, ℕ → Bool)} (hK : IsComputableOperator cantorObs (koopmanCLM F)) :
    IsComputableSymbolicMap F := by
  have hK' : IsComputableOperator cantorEffectiveAlgebra.obs (koopmanCLM F) :=
    cantorEffectiveAlgebra_obs.symm ▸ hK
  obtain ⟨iterApprox, hiter_comp, hiter_fast⟩ :=
    cantorEffectiveAlgebra.exists_computable_iter_approx hK'
  rw [cantorEffectiveAlgebra_obs] at hiter_fast
  let approxBit : ℕ → ℕ := fun i ↦ iterApprox (bitObsCode i) 1 2
  have happrox_comp : Computable approxBit :=
    hiter_comp.comp (Computable.pair
      (Computable.pair primrec_bitObsCode.to_comp (Computable.const 1)) (Computable.const 2))
  let d : ℕ → ℕ := fun i ↦ cantorObsDepth (approxBit i)
  have hd_comp : Computable d := computable_cantorObsDepth.comp happrox_comp
  obtain ⟨ltB, hlt_comp, hlt_spec⟩ := ComputablePred.computable_iff.mp computablePred_rat_lt
  have hlt_iff : ∀ p : ℚ × ℚ, ltB p = true ↔ p.1 < p.2 := fun p ↦
    Iff.of_eq (congrFun hlt_spec p).symm
  have hbit_eq : ∀ (x : ℕ → Bool) (i : ℕ),
      ltB (1 / 2, ((cantorObsTable (approxBit i)).getD (prefixIndex (d i) x) 0).1) =
        (F x) i := fun x i ↦ by
    have hfast := hiter_fast (bitObsCode i) 1 2
    rw [pow_one] at hfast
    have hpt : ‖cantorObs (approxBit i) x - cantorObs (bitObsCode i) (F x)‖ ≤ 1 / 4 := by
      calc ‖cantorObs (approxBit i) x - cantorObs (bitObsCode i) (F x)‖
          = ‖(cantorObs (approxBit i) - koopmanCLM F (cantorObs (bitObsCode i))) x‖ := by
            rw [ContinuousMap.sub_apply, koopmanCLM_apply]
        _ ≤ ‖cantorObs (approxBit i) - koopmanCLM F (cantorObs (bitObsCode i))‖ :=
            ContinuousMap.norm_coe_le_norm _ x
        _ ≤ (2 : ℝ) ^ (-(2 : ℤ)) := hfast
        _ = 1 / 4 := by norm_num
    have hre_abs : |(((cantorObsTable (approxBit i)).getD (prefixIndex (d i) x) 0).1 : ℝ) -
        (if (F x) i = true then (1 : ℝ) else 0)| ≤ 1 / 4 := by
      have hre := (Complex.abs_re_le_norm
        (cantorObs (approxBit i) x - cantorObs (bitObsCode i) (F x))).trans hpt
      rwa [Complex.sub_re, cantorObs_apply_def, gaussRatToComplex_re, cantorObs_bitObsCode_apply,
        show (if (F x) i = true then (1 : ℂ) else 0).re =
          if (F x) i = true then (1 : ℝ) else 0 by cases (F x) i <;> simp] at hre
    set q : ℚ := ((cantorObsTable (approxBit i)).getD (prefixIndex (d i) x) 0).1
    refine Bool.eq_iff_iff.mpr ((hlt_iff (1 / 2, q)).trans ?_)
    cases hFxi : (F x) i
    · simp only [hFxi, Bool.false_eq_true, ↓reduceIte, sub_zero] at hre_abs ⊢
      refine ⟨fun hlt ↦ ?_, False.elim⟩
      have hlt' : ((1 / 2 : ℚ) : ℝ) < (q : ℝ) := Rat.cast_lt.mpr hlt
      push_cast at hlt'
      linarith [(abs_le.mp hre_abs).2]
    · simp only [hFxi, ↓reduceIte, iff_true] at hre_abs ⊢
      have hlo : ((1 / 2 : ℚ) : ℝ) < (q : ℝ) := by
        push_cast
        linarith [(abs_le.mp hre_abs).1]
      exact Rat.cast_lt.mp hlo
  let maxD : ℕ → ℕ := Nat.rec 0 (fun i acc ↦ max acc (d i))
  have hmaxD_comp : Computable maxD :=
    (Computable.nat_rec Computable.id (Computable.const 0)
      (Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
        (hd_comp.comp (Computable.fst.comp Computable.snd))).to₂).of_eq fun _ ↦ rfl
  have hmaxD_mono : Monotone maxD := monotone_nat_of_le_succ fun m ↦ le_max_left (maxD m) (d m)
  have hd_le_maxD : ∀ {i m : ℕ}, i < m → d i ≤ maxD m := fun {i _} hi ↦
    (le_max_right (maxD i) (d i)).trans (hmaxD_mono hi)
  let countReady : ℕ → ℕ → ℕ := fun n ↦
    Nat.rec 0 (fun m acc ↦ bif decide (maxD (m + 1) ≤ n) then m + 1 else acc)
  let outLen : ℕ → ℕ := fun n ↦ countReady n n
  have houtLen_comp : Computable outLen := by
    have hm1 : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.2.1 + 1 :=
      Computable.succ.comp (Computable.fst.comp Computable.snd)
    have hcond : Computable fun p : ℕ × (ℕ × ℕ) ↦ decide (maxD (p.2.1 + 1) ≤ p.1) :=
      Primrec.nat_le.decide.to_comp.comp (hmaxD_comp.comp hm1) Computable.fst
    exact (Computable.nat_rec Computable.id (Computable.const 0)
      (Computable.cond hcond hm1 (Computable.snd.comp Computable.snd)).to₂).of_eq fun _ ↦ rfl
  have hle_countReady : ∀ (n m k : ℕ), k ≤ countReady n m ↔ k ≤ m ∧ maxD k ≤ n := by
    intro n m
    induction m with
    | zero =>
      intro k
      change k ≤ 0 ↔ k ≤ 0 ∧ maxD k ≤ n
      refine ⟨fun hk ↦ ⟨hk, ?_⟩, And.left⟩
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
      exact Nat.zero_le n
    | succ m ih =>
      intro k
      change k ≤ (bif decide (maxD (m + 1) ≤ n) then m + 1 else countReady n m) ↔
        k ≤ m + 1 ∧ maxD k ≤ n
      by_cases hle : maxD (m + 1) ≤ n
      · simp only [decide_eq_true hle, Bool.cond_true]
        exact ⟨fun hk ↦ ⟨hk, (hmaxD_mono hk).trans hle⟩, And.left⟩
      · simp only [decide_eq_false hle, Bool.cond_false, ih]
        refine ⟨fun ⟨hkm, hkn⟩ ↦ ⟨Nat.le_succ_of_le hkm, hkn⟩, fun ⟨hk, hkn⟩ ↦ ⟨?_, hkn⟩⟩
        rcases eq_or_lt_of_le hk with rfl | hlt
        · exact absurd hkn hle
        · exact Nat.lt_succ_iff.mp hlt
  have hle_outLen : ∀ {k n : ℕ}, k ≤ outLen n ↔ k ≤ n ∧ maxD k ≤ n := fun {k n} ↦
    hle_countReady n n k
  have houtLen_mono : Monotone outLen := fun n₁ n₂ hn ↦ by
    obtain ⟨h1, h2⟩ := hle_outLen.mp (le_refl (outLen n₁))
    exact hle_outLen.mpr ⟨h1.trans hn, h2.trans hn⟩
  have hd_le_of_lt_outLen : ∀ {i n : ℕ}, i < outLen n → d i ≤ n := fun {i _} hi ↦
    (hd_le_maxD (Nat.lt_succ_self i)).trans (hle_outLen.mp hi).2
  let M : List Bool → List Bool := fun w ↦
    (List.range (outLen w.length)).map fun i ↦
      ltB (1 / 2, ((cantorObsTable (approxBit i)).getD (wordPrefixIndex (w.take (d i))) 0).1)
  have hM_comp : Computable M := by
    have hrange : Computable fun w : List Bool ↦ List.range (outLen w.length) :=
      Primrec.list_range.to_comp.comp (houtLen_comp.comp Primrec.list_length.to_comp)
    have htake : Computable fun p : List Bool × ℕ ↦ p.1.take (d p.2) :=
      Primrec.list_take.to_comp.comp (hd_comp.comp Computable.snd) Computable.fst
    have hget : Computable fun p : List Bool × ℕ ↦
        ((cantorObsTable (approxBit p.2)).getD (wordPrefixIndex (p.1.take (d p.2))) 0).1 :=
      Computable.fst.comp ((Primrec.list_getD (0 : ℚ × ℚ)).to_comp.comp
        (primrec_cantorObsTable.to_comp.comp (happrox_comp.comp Computable.snd))
        (primrec_wordPrefixIndex.to_comp.comp htake))
    exact (Computable.list_map hrange
      (hlt_comp.comp (Computable.pair (Computable.const (1 / 2 : ℚ)) hget)).to₂).of_eq fun _ ↦ rfl
  have hM_mono : IsPrefixMonotone M := by
    rw [isPrefixMonotone_iff]
    rintro u _ ⟨t, rfl⟩
    have hlen : outLen u.length ≤ outLen (u.length + t.length) :=
      houtLen_mono (Nat.le_add_right _ _)
    rw [List.prefix_iff_eq_take]
    refine List.ext_getElem (by simp [M, hlen]) fun i hi _ ↦ ?_
    have hi_lt : i < outLen u.length := by simpa [M] using hi
    simp only [M, List.getElem_take, List.getElem_map, List.getElem_range]
    rw [List.take_append_of_le_length (hd_le_of_lt_outLen hi_lt)]
  refine ⟨M, hM_comp, hM_mono, fun x ↦ hM_mono.mem_evalWordMachine_iff.mpr ⟨?_, ?_⟩⟩
  · intro m
    refine ⟨max (m + 1) (maxD (m + 1)), ?_⟩
    simp only [M, List.length_map, List.length_range, length_prefixWord]
    exact hle_outLen.mpr ⟨le_max_left _ _, le_max_right _ _⟩
  · intro n
    refine PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_
    have hi_lt : i < outLen n := by simpa [M] using hi
    have hd_le : d i ≤ n := hd_le_of_lt_outLen hi_lt
    have htake : (prefixWord x n).take (d i) = prefixWord x (d i) :=
      List.ext_getElem (by simp [hd_le]) fun j hj _ ↦ by simp
    simp only [M, List.getElem_map, List.getElem_range]
    rw [htake, ← prefixIndex_eq_wordPrefixIndex, hbit_eq x i]

/-- Exact computability equivalence on Cantor space: a continuous map
$F \in C(\mathbb{N} \to \mathrm{Bool}, \mathbb{N} \to \mathrm{Bool})$ is Type-2 computable
(`IsComputableSymbolicMap F`) if and only if its Koopman operator `koopmanCLM F` is
Pour-El–Richards computable with respect to `cantorObs`. -/
theorem isComputableSymbolicMap_iff_isComputableOperator
    {F : C(ℕ → Bool, ℕ → Bool)} :
    IsComputableSymbolicMap F ↔ IsComputableOperator cantorObs (koopmanCLM F) :=
  ⟨IsComputableSymbolicMap.isComputableOperator, isComputableSymbolicMap_of_isComputableOperator⟩

/-- Every continuous map $F \in C(\mathbb{N} \to \mathrm{Bool}, \mathbb{N} \to \mathrm{Bool})$
whose Koopman operator `koopmanCLM F` is Pour-El–Richards computable with respect to `cantorObs`
acts via a total computable index map `koopCode : ℕ → ℕ` on `cantorObs`. -/
theorem exists_computable_koopman_code_of_isComputableOperator
    {F : C(ℕ → Bool, ℕ → Bool)} (hK : IsComputableOperator cantorObs (koopmanCLM F)) :
    ∃ koopCode : ℕ → ℕ, Computable koopCode ∧
      ∀ k : ℕ, cantorObs (koopCode k) = koopmanCLM F (cantorObs k) :=
  exists_computable_koopman_code_of_isComputableSymbolicMap
    (isComputableSymbolicMap_of_isComputableOperator hK)

/-! ### 3. Concrete intended-domain symbolic dynamical systems on `ℕ → Bool` -/

/-- The continuous one-sided shift $(x_0, x_1, \dots) \mapsto (x_1, x_2, \dots)$ on `ℕ → Bool`. -/
def shiftCantorMap : C(ℕ → Bool, ℕ → Bool) where
  toFun x n := x (n + 1)
  continuous_toFun := continuous_pi fun n ↦ continuous_apply (n + 1)

/-- Definitional equality for `shiftCantorMap`. -/
theorem shiftCantorMap_def (x : ℕ → Bool) : shiftCantorMap x = fun n ↦ x (n + 1) := by rfl

/-- Coordinatewise evaluation of `shiftCantorMap`. -/
@[simp, grind =] theorem shiftCantorMap_apply (x : ℕ → Bool) (n : ℕ) :
    shiftCantorMap x n = x (n + 1) := by rfl

/-- `shiftCantorMap` is Type-2 computable (`IsComputableSymbolicMap`), realized by `List.tail`. -/
theorem isComputableSymbolicMap_shiftCantorMap : IsComputableSymbolicMap shiftCantorMap := by
  have hmono : IsPrefixMonotone (@List.tail Bool) := by
    rw [isPrefixMonotone_iff]; intro u v huv
    rcases u with _ | ⟨a, u'⟩
    · exact List.nil_prefix
    · rcases v with _ | ⟨b, v'⟩
      · cases List.eq_nil_of_prefix_nil huv
      · exact (List.cons_prefix_cons.mp huv).2
  refine ⟨List.tail, Primrec.list_tail.to_comp, hmono, fun x ↦
    hmono.mem_evalWordMachine_iff.mpr ⟨fun k ↦ ⟨k + 2, by simp⟩, fun n ↦ ?_⟩⟩
  refine PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_
  cases n with
  | zero => simp at hi
  | succ m =>
    have hget : ((prefixWord x (m + 1)).tail)[i] =
        (prefixWord x (m + 1))[i + 1]'(by simp at hi ⊢; omega) := List.getElem_tail hi
    rw [hget, getElem_prefixWord, shiftCantorMap_apply]

/-- `koopmanCLM shiftCantorMap` is Pour-El–Richards computable with respect to `cantorObs`. -/
theorem isComputableOperator_koopmanCLM_shiftCantorMap :
    IsComputableOperator cantorObs (koopmanCLM shiftCantorMap) :=
  isComputableSymbolicMap_shiftCantorMap.isComputableOperator

/-- The continuous coordinate-flip map negating coordinate $k$ on Cantor space `ℕ → Bool`. -/
def flipAtCantorMap (k : ℕ) : C(ℕ → Bool, ℕ → Bool) where
  toFun := PiNat.flipAt k
  continuous_toFun := (PiNat.flipAt k).continuous

/-- Definitional equality for `flipAtCantorMap`. -/
theorem flipAtCantorMap_def (k : ℕ) (x : ℕ → Bool) :
    flipAtCantorMap k x = PiNat.flipAt k x := by rfl

/-- Evaluation of `flipAtCantorMap`. -/
@[simp, grind =] theorem flipAtCantorMap_apply (k : ℕ) (x : ℕ → Bool) :
    flipAtCantorMap k x = PiNat.flipAt k x := by rfl

/-- Every coordinate-flip map `flipAtCantorMap k` on `ℕ → Bool` is Type-2 computable. -/
theorem isComputableSymbolicMap_flipAtCantorMap (k : ℕ) :
    IsComputableSymbolicMap (flipAtCantorMap k) := by
  let M : List Bool → List Bool := fun w ↦ if w.length ≤ k then [] else w.modify k not
  have hprim : Primrec M :=
    Primrec.ite (Primrec.nat_le.comp Primrec.list_length (Primrec.const k))
      (Primrec.const []) ((Primrec.list_modify Primrec.not).comp Primrec.id (Primrec.const k))
  have hmono : IsPrefixMonotone M := by
    rw [isPrefixMonotone_iff]; intro u v huv
    by_cases hu : u.length ≤ k
    · simp [M, hu]
    · have hv : ¬ v.length ≤ k := fun h ↦ hu (huv.length_le.trans h)
      simp only [M, hu, hv, ↓reduceIte, List.prefix_iff_eq_take]
      refine List.ext_getElem (by simp [huv.length_le]) fun i hi₁ _ ↦ ?_
      rw [List.getElem_take, List.getElem_modify, List.getElem_modify,
        huv.getElem (by simpa using hi₁)]
  refine ⟨M, hprim.to_comp, hmono, fun x ↦ hmono.mem_evalWordMachine_iff.mpr ⟨?_, ?_⟩⟩
  · intro m; refine ⟨max (m + 1) (k + 1), ?_⟩
    have hnot : ¬ (max (m + 1) (k + 1) ≤ k) := by omega
    simp only [M, length_prefixWord, hnot, ↓reduceIte, List.length_modify]; omega
  · intro n; dsimp only [M]; split_ifs with hn
    · simp
    · refine PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_
      rw [flipAtCantorMap_apply, List.getElem_modify]
      rcases eq_or_ne k i with rfl | hne <;> simp [*, Ne.symm, getElem_prefixWord]

/-- `koopmanCLM (flipAtCantorMap k)` is Pour-El–Richards computable with respect to `cantorObs`. -/
theorem isComputableOperator_koopmanCLM_flipAtCantorMap (k : ℕ) :
    IsComputableOperator cantorObs (koopmanCLM (flipAtCantorMap k)) :=
  (isComputableSymbolicMap_flipAtCantorMap k).isComputableOperator

end SymbolicKoopman

end Papers.arxiv_2510_05863
