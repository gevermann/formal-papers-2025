module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlei Liu, "Multiplication of polynomials
   over the binary field", arXiv:2505.03101v1, https://arxiv.org/abs/2505.03101v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2505_03101.CircuitCombinators

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Polynomial Vector Encodings and Modular Multiplication Bit Gadgets

Coefficient-vector polynomial encodings (`polyOfVec`) and schoolbook and Barrett modular
polynomial multiplication gadgets over $\mathbb{F}_2 = \mathrm{ZMod}\, 2$, together with the
power-basis bridge to bit-level circuit lowering.

## Main declarations

- `Papers.«arxiv-2505.03101».polyOfVec`: polynomial encoding of a coefficient vector
  `Fin d → R`, with `polyOfVec_def`, `coeff_polyOfVec`, `polyOfVec_add`, `degree_polyOfVec_lt`,
  `natDegree_polyOfVec_lt`, `polyOfVec_injective`, and `polyOfVec_eq_iff`.
- `Papers.«arxiv-2505.03101».schoolbookPolyMulCircuit`, `schoolbookModMulGadget`,
  `barrettModMulGadget`, `mulGadget_of_modMulGadget`: schoolbook ($\le 3d^2$) and Barrett
  ($\le 3\,\mathrm{totalCount}(M) + d$) modular multiplication gadgets and their power-basis
  bridge to `lowerToBitCircuit`.

## Source correspondence

Supports the bit-operation complexity accounting over $\mathrm{GF}(2^{2^L})$ and the coarse
multiplication bound $2^{2L+2}$ in `main.tex` (Section 5).
-/

public section

namespace Papers.arxiv_2505_03101

open Finset

/-! ### Polynomial and Modular Multiplication Bit Gadgets -/

section PolynomialAndModularGadgets

/-- Polynomial in $R[X]$ encoded by coefficient vector $x : \mathrm{Fin}\, d \to R$. -/
@[expose] noncomputable def polyOfVec {R : Type*} [Semiring R] {d : ℕ} (x : Fin d → R) :
    Polynomial R :=
  ∑ i : Fin d, Polynomial.C (x i) * Polynomial.X ^ i.val

/-- Definitional expansion of `polyOfVec`. -/
lemma polyOfVec_def {R : Type*} [Semiring R] {d : ℕ} (x : Fin d → R) :
    polyOfVec x = ∑ i : Fin d, Polynomial.C (x i) * Polynomial.X ^ i.val := rfl

/-- Coefficient formula for `polyOfVec x`. -/
lemma coeff_polyOfVec {R : Type*} [Semiring R] {d : ℕ} (x : Fin d → R) (m : ℕ) :
    (polyOfVec x).coeff m = if hm : m < d then x ⟨m, hm⟩ else 0 := by
  rw [polyOfVec_def, Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m < d
  · rw [dite_eq_left hm]
    trans ∑ i : Fin d, if i = (⟨m, hm⟩ : Fin d) then x i else 0
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Fin.ext_iff, eq_comm]
    · simp
  · rw [dite_eq_right hm]
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (fun heq ↦ (hm (by omega)).elim)

/-- Coefficients of `polyOfVec x` vanish at all degrees $m \ge d$. -/
lemma coeff_polyOfVec_ge {R : Type*} [Semiring R] {d : ℕ} (x : Fin d → R) {m : ℕ} (hm : d ≤ m) :
    (polyOfVec x).coeff m = 0 := by rw [coeff_polyOfVec, dite_eq_right (Nat.not_lt.mpr hm)]

/-- Any polynomial vanishing in degrees $\ge d$ equals `polyOfVec` of its first $d$ coefficients. -/
lemma polyOfVec_coeff_eq_self {R : Type*} [Semiring R] {d : ℕ} (p : Polynomial R)
    (hp : ∀ m, d ≤ m → p.coeff m = 0) : polyOfVec (fun i : Fin d ↦ p.coeff i.val) = p := by
  ext m; rw [coeff_polyOfVec]; by_cases hm : m < d
  · rw [dite_eq_left hm]
  · rw [dite_eq_right hm, hp m (Nat.not_lt.mp hm)]

/-- `polyOfVec` is additive in the coefficient vector. -/
@[simp, grind =] lemma polyOfVec_add {R : Type*} [Semiring R] {d : ℕ} (x y : Fin d → R) :
    polyOfVec (x + y) = polyOfVec x + polyOfVec y := by
  ext m; simp only [coeff_polyOfVec, Polynomial.coeff_add, Pi.add_apply]; split_ifs <;> simp

/-- Every polynomial encoded by a length-$d$ coefficient vector has degree strictly less than
$d$. -/
lemma degree_polyOfVec_lt {R : Type*} [Semiring R] {d : ℕ} (x : Fin d → R) :
    (polyOfVec x).degree < d :=
  (Polynomial.degree_lt_iff_coeff_zero _ _).mpr
    fun _ hm ↦ coeff_polyOfVec_ge x hm

/-- For $d > 0$, every polynomial encoded by a length-$d$ vector has `natDegree < d`. -/
lemma natDegree_polyOfVec_lt {R : Type*} [Semiring R] {d : ℕ} (x : Fin d → R) (hd : 0 < d) :
    (polyOfVec x).natDegree < d := by
  by_cases hp : polyOfVec x = 0
  · simpa [hp] using hd
  · have hdeg := degree_polyOfVec_lt x
    rw [Polynomial.degree_eq_natDegree hp] at hdeg
    exact WithBot.coe_lt_coe.mp hdeg

/-- `polyOfVec` is injective on coefficient vectors of length $d$. -/
lemma polyOfVec_injective {R : Type*} [Semiring R] {d : ℕ} :
    Function.Injective (polyOfVec (R := R) (d := d)) := fun x y h ↦ by
  ext i
  have hc := congrArg (fun p : Polynomial R ↦ p.coeff i.val) h
  simpa [coeff_polyOfVec, i.isLt] using hc

/-- Two length-$d$ vectors encode the same polynomial if and only if they are equal. -/
@[simp, grind =] lemma polyOfVec_eq_iff {R : Type*} [Semiring R] {d : ℕ} (x y : Fin d → R) :
    polyOfVec x = polyOfVec y ↔ x = y :=
  polyOfVec_injective.eq_iff

/-- Coefficients of the product of two length-$d$ encoded polynomials vanish in degrees $\ge 2d$. -/
lemma coeff_polyOfVec_mul_ge {R : Type*} [Semiring R] {d : ℕ} (x y : Fin d → R) {m : ℕ}
    (hm : 2 * d ≤ m) : (polyOfVec x * polyOfVec y).coeff m = 0 := by
  rw [Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun uv huv ↦ ?_
  have huv' := Finset.mem_antidiagonal.mp huv
  by_cases h1 : d ≤ uv.1
  · rw [coeff_polyOfVec_ge x h1, zero_mul]
  · rw [coeff_polyOfVec_ge y (by omega), mul_zero]

private noncomputable def allPairsMulCircuit (d : ℕ) :
    ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin d × Fin d) where
  size := d * d
  gates k := let p := finProdFinEquiv.symm k; .mul (.input (.inl p.1)) (.input (.inr p.2))
  outputs p := .gate (finProdFinEquiv p)

private lemma mulCount_allPairsMulCircuit (d : ℕ) : (allPairsMulCircuit d).mulCount = d ^ 2 := by
  rw [ArithCircuit.mulCount_eq_size_of_forall (fun _ ↦ ArithGate.isMul_mul)]
  exact (sq d).symm

private lemma addCount_allPairsMulCircuit (d : ℕ) : (allPairsMulCircuit d).addCount = 0 :=
  ArithCircuit.addCount_eq_zero_of_forall (fun _ ↦ ArithGate.isAdd_mul)

private lemma eval_allPairsMulCircuit (d : ℕ) (x y : Fin d → ZMod 2) (p : Fin d × Fin d) :
    (allPairsMulCircuit d).eval (Sum.elim x y) p = x p.1 * y p.2 := by
  rw [ArithCircuit.eval_def, ArithCircuit.wireVal_def]; dsimp only [allPairsMulCircuit]
  rw [ArithWire.evalVal_gate, ArithCircuit.gateVal_eq]; dsimp only
  rw [ArithGate.evalVal_mul, ArithWire.evalVal_input, ArithWire.evalVal_input]
  rw [show (finProdFinEquiv.symm ⟨(finProdFinEquiv p).val, (finProdFinEquiv p).isLt⟩) = p from
    finProdFinEquiv.symm_apply_apply p]; rfl

private abbrev diagPairs (d : ℕ) (k : Fin (2 * d)) : Type :=
  { p : Fin d × Fin d // p.1.val + p.2.val = k.val }

private lemma sum_card_diagPairs (d : ℕ) :
    ∑ k : Fin (2 * d), Fintype.card (diagPairs d k) = d ^ 2 := by
  let e : ((k : Fin (2 * d)) × diagPairs d k) ≃ Fin d × Fin d :=
    { toFun s := s.2.1, invFun p := ⟨⟨p.1.val + p.2.val, by omega⟩, ⟨p, rfl⟩⟩,
      left_inv s := by
        rcases s with ⟨⟨kv, hkv⟩, ⟨p, hp⟩⟩; dsimp only at hp ⊢; subst hp; rfl,
      right_inv _ := rfl }
  rw [← Fintype.card_sigma, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, sq]

/-- Schoolbook bit-circuit multiplying two degree-$< d$ polynomials over $\mathrm{ZMod}\, 2$. -/
noncomputable def schoolbookPolyMulCircuit (d : ℕ) :
    ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin (2 * d)) :=
  ArithCircuit.compose (allPairsMulCircuit d) <|
    ArithCircuit.concatFinVec fun k : Fin (2 * d) ↦
      ArithCircuit.compose
        (ArithCircuit.proj (fun i ↦ ((Fintype.equivFin (diagPairs d k)).symm i).1))
        (ArithCircuit.sumFin (Fintype.card (diagPairs d k)))

/-- The schoolbook polynomial multiplication circuit uses exactly $d^2$ bit multiplications. -/
theorem schoolbookPolyMulCircuit_mulCount (d : ℕ) :
    (schoolbookPolyMulCircuit d).mulCount = d ^ 2 := by
  simp [schoolbookPolyMulCircuit, mulCount_allPairsMulCircuit]

/-- The schoolbook polynomial multiplication circuit uses at most $d^2$ bit additions. -/
theorem schoolbookPolyMulCircuit_addCount_le (d : ℕ) :
    (schoolbookPolyMulCircuit d).addCount ≤ d ^ 2 := by
  simp only [schoolbookPolyMulCircuit, ArithCircuit.addCount_compose, addCount_allPairsMulCircuit,
    zero_add, ArithCircuit.addCount_concatFinVec, ArithCircuit.addCount_proj,
    ArithCircuit.addCount_sumFin]
  exact (Finset.sum_le_sum fun _ _ ↦ Nat.sub_le _ _).trans_eq (sum_card_diagPairs d)

/-- The schoolbook polynomial multiplication circuit uses at most $2 d^2$ total bit gates. -/
theorem schoolbookPolyMulCircuit_totalCount_le (d : ℕ) :
    (schoolbookPolyMulCircuit d).totalCount ≤ 2 * d ^ 2 := by
  rw [ArithCircuit.totalCount_def, schoolbookPolyMulCircuit_mulCount]
  have ha := schoolbookPolyMulCircuit_addCount_le d; omega

private lemma sum_antidiag_filter_lt {d m : ℕ} (f g : ℕ → ZMod 2)
    (hf : ∀ i, d ≤ i → f i = 0) (hg : ∀ j, d ≤ j → g j = 0) :
    ∑ uv ∈ Finset.antidiagonal m, f uv.1 * g uv.2 =
      ∑ uv ∈ (Finset.antidiagonal m).filter (fun uv : ℕ × ℕ ↦ uv.1 < d ∧ uv.2 < d),
        f uv.1 * g uv.2 := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal m)
    (fun uv : ℕ × ℕ ↦ uv.1 < d ∧ uv.2 < d)]
  have hz : ∑ uv ∈ (Finset.antidiagonal m).filter (fun uv : ℕ × ℕ ↦ ¬ (uv.1 < d ∧ uv.2 < d)),
      f uv.1 * g uv.2 = 0 := by
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    have hn := (Finset.mem_filter.mp huv).2
    by_cases h1 : uv.1 < d
    · rw [hg uv.2 (by omega), mul_zero]
    · rw [hf uv.1 (Nat.not_lt.mp h1), zero_mul]
  rw [hz, add_zero]

/-- Correctness of `schoolbookPolyMulCircuit`: computes the exact product coefficients. -/
theorem schoolbookPolyMulCircuit_eval (d : ℕ) (x y : Fin d → ZMod 2) (k : Fin (2 * d)) :
    (schoolbookPolyMulCircuit d).eval (Sum.elim x y) k =
      (polyOfVec x * polyOfVec y).coeff k.val := by
  simp only [schoolbookPolyMulCircuit, ArithCircuit.eval_compose, ArithCircuit.eval_concatFinVec,
    ArithCircuit.eval_proj, ArithCircuit.eval_sumFin]
  have hev : ∀ i : Fin (Fintype.card (diagPairs d k)),
      (allPairsMulCircuit d).eval (Sum.elim x y)
        ((Fintype.equivFin (diagPairs d k)).symm i).1 =
        x ((Fintype.equivFin (diagPairs d k)).symm i).1.1 *
          y ((Fintype.equivFin (diagPairs d k)).symm i).1.2 := fun i ↦
    eval_allPairsMulCircuit d x y _
  simp_rw [Function.comp_apply, hev]
  rw [Fintype.sum_equiv (Fintype.equivFin (diagPairs d k)).symm _
    (fun p : diagPairs d k ↦ x p.1.1 * y p.1.2) (fun _ ↦ rfl), Polynomial.coeff_mul,
    sum_antidiag_filter_lt _ _ (fun _ h ↦ coeff_polyOfVec_ge x h)
      (fun _ h ↦ coeff_polyOfVec_ge y h)]
  refine Finset.sum_bij (fun p _ ↦ (p.1.1.val, p.1.2.val)) ?_ ?_ ?_ ?_
  · intro p _; simp only [mem_filter, mem_antidiagonal]; exact ⟨p.2, p.1.1.isLt, p.1.2.isLt⟩
  · intro _ _ _ _ h
    exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
  · intro uv huv; simp only [mem_filter, mem_antidiagonal] at huv
    exact ⟨⟨(⟨uv.1, huv.2.1⟩, ⟨uv.2, huv.2.2⟩), huv.1⟩, mem_univ _, rfl⟩
  · intro p _
    rw [coeff_polyOfVec x p.1.1.val, dite_eq_left p.1.1.isLt,
      coeff_polyOfVec y p.1.2.val, dite_eq_left p.1.2.isLt]

private lemma add_modByMonic' {R : Type*} [Ring R] {p q μ : Polynomial R} (hμ : μ.Monic) :
    (p + q) %ₘ μ = p %ₘ μ + q %ₘ μ := by
  nontriviality R
  refine (Polynomial.div_modByMonic_unique (p /ₘ μ + q /ₘ μ) (p %ₘ μ + q %ₘ μ) hμ ⟨?_, ?_⟩).2
  · have hp := Polynomial.modByMonic_add_div p μ; have hq := Polynomial.modByMonic_add_div q μ
    calc (p %ₘ μ + q %ₘ μ) + μ * (p /ₘ μ + q /ₘ μ)
        = (p %ₘ μ + μ * (p /ₘ μ)) + (q %ₘ μ + μ * (q /ₘ μ)) := by rw [mul_add]; abel
      _ = p + q := by rw [hp, hq]
  · exact (Polynomial.degree_add_le _ _).trans_lt
      (max_lt (Polynomial.degree_modByMonic_lt p hμ) (Polynomial.degree_modByMonic_lt q hμ))

private lemma finset_sum_modByMonic {R ι : Type*} [Ring R] (s : Finset ι)
    (f : ι → Polynomial R) {μ : Polynomial R} (hμ : μ.Monic) :
    (∑ i ∈ s, f i) %ₘ μ = ∑ i ∈ s, f i %ₘ μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | @insert a s ha ih => simp only [Finset.sum_insert ha, add_modByMonic' hμ, ih]

private lemma c_mul_modByMonic_zmod2 (c : ZMod 2) (p μ : Polynomial (ZMod 2)) :
    (Polynomial.C c * p) %ₘ μ = Polynomial.C c * (p %ₘ μ) := by
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hc with rfl | rfl <;> simp

private abbrev modSupport (d : ℕ) (μ : Polynomial (ZMod 2)) (j : Fin d) : Type :=
  { m : Fin (2 * d) // (Polynomial.X ^ m.val %ₘ μ).coeff j.val = 1 }

private lemma card_modSupport_sub_one_le {d : ℕ} (μ : Polynomial (ZMod 2))
    (hμ : μ.natDegree = d) (hμm : μ.Monic) (j : Fin d) :
    Fintype.card (modSupport d μ j) - 1 ≤ d := by
  let f : modSupport d μ j → Unit ⊕ Fin d := fun m ↦
    if hm : m.1.val < d then Sum.inl () else Sum.inr ⟨m.1.val - d, by omega⟩
  have hlt : ∀ m : modSupport d μ j, m.1.val < d → m.1.val = j.val := fun m hm ↦ by
    have hdeg : (Polynomial.X ^ m.1.val : Polynomial (ZMod 2)).degree < μ.degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hμm.ne_zero, hμ]
      exact WithBot.coe_lt_coe.mpr hm
    have hc := m.2
    rw [(Polynomial.modByMonic_eq_self_iff hμm).mpr hdeg, Polynomial.coeff_X_pow] at hc
    by_contra hne; rw [ite_eq_right (Ne.symm hne)] at hc; exact zero_ne_one hc
  have hinj : Function.Injective f := fun m₁ m₂ heq ↦ by
    dsimp only [f] at heq
    by_cases h1 : m₁.1.val < d <;> by_cases h2 : m₂.1.val < d
    · exact Subtype.ext (Fin.ext ((hlt m₁ h1).trans (hlt m₂ h2).symm))
    · simp only [dite_eq_left h1, dite_eq_right h2] at heq; exact (Sum.inl_ne_inr heq).elim
    · simp only [dite_eq_right h1, dite_eq_left h2] at heq; exact (Sum.inl_ne_inr heq.symm).elim
    · simp only [dite_eq_right h1, dite_eq_right h2] at heq
      have hval : m₁.1.val - d = m₂.1.val - d := congrArg Fin.val (Sum.inr.inj heq)
      exact Subtype.ext (Fin.ext (by omega))
  have hle := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at hle; omega

private noncomputable def modReduceCircuit (d : ℕ) (μ : Polynomial (ZMod 2)) :
    ArithCircuit (ZMod 2) (Fin (2 * d)) (Fin d) :=
  ArithCircuit.concatFinVec fun j : Fin d ↦
    ArithCircuit.compose
      (ArithCircuit.proj (fun i ↦ ((Fintype.equivFin (modSupport d μ j)).symm i).1))
      (ArithCircuit.sumFin (Fintype.card (modSupport d μ j)))

/-- Schoolbook modular multiplication gadget modulo monic $\mu$ of degree $d$. -/
noncomputable def schoolbookModMulGadget {d : ℕ} (μ : Polynomial (ZMod 2))
    (_hμ : μ.natDegree = d) (_hμm : μ.Monic) :
    ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin d) :=
  ArithCircuit.compose (schoolbookPolyMulCircuit d) (modReduceCircuit d μ)

/-- The schoolbook modular multiplication gadget uses exactly $d^2$ bit multiplications. -/
theorem schoolbookModMulGadget_mulCount {d : ℕ} (μ : Polynomial (ZMod 2))
    (hμ : μ.natDegree = d) (hμm : μ.Monic) :
    (schoolbookModMulGadget μ hμ hμm).mulCount = d ^ 2 := by
  simp [schoolbookModMulGadget, modReduceCircuit, schoolbookPolyMulCircuit_mulCount]

/-- The schoolbook modular multiplication gadget uses at most $3 d^2$ total bit gates. -/
theorem schoolbookModMulGadget_totalCount_le {d : ℕ} (μ : Polynomial (ZMod 2))
    (hμ : μ.natDegree = d) (hμm : μ.Monic) :
    (schoolbookModMulGadget μ hμ hμm).totalCount ≤ 3 * d ^ 2 := by
  have hpoly := schoolbookPolyMulCircuit_totalCount_le d
  have hred : (modReduceCircuit d μ).totalCount ≤ d ^ 2 := by
    simp only [modReduceCircuit, ArithCircuit.totalCount_concatFinVec,
      ArithCircuit.totalCount_compose, ArithCircuit.totalCount_proj, zero_add,
      ArithCircuit.totalCount_sumFin]
    exact (Finset.sum_le_sum fun j _ ↦ card_modSupport_sub_one_le μ hμ hμm j).trans_eq
      (by simp [sq])
  rw [schoolbookModMulGadget, ArithCircuit.totalCount_compose]; omega

/-- Correctness of `schoolbookModMulGadget`: computes `(polyOfVec x * polyOfVec y) %ₘ μ`. -/
theorem schoolbookModMulGadget_eval {d : ℕ} (μ : Polynomial (ZMod 2))
    (hμ : μ.natDegree = d) (hμm : μ.Monic) (x y : Fin d → ZMod 2) (j : Fin d) :
    (schoolbookModMulGadget μ hμ hμm).eval (Sum.elim x y) j =
      ((polyOfVec x * polyOfVec y) %ₘ μ).coeff j.val := by
  simp only [schoolbookModMulGadget, modReduceCircuit, ArithCircuit.eval_compose,
    ArithCircuit.eval_concatFinVec, ArithCircuit.eval_proj, ArithCircuit.eval_sumFin]
  simp_rw [Function.comp_apply, schoolbookPolyMulCircuit_eval]
  rw [Fintype.sum_equiv (Fintype.equivFin (modSupport d μ j)).symm _
    (fun m : modSupport d μ j ↦ (polyOfVec x * polyOfVec y).coeff m.1.val) (fun _ ↦ rfl)]
  have hdecomp : polyOfVec x * polyOfVec y =
      ∑ m : Fin (2 * d),
        Polynomial.C ((polyOfVec x * polyOfVec y).coeff m.val) * Polynomial.X ^ m.val :=
    (polyOfVec_coeff_eq_self (polyOfVec x * polyOfVec y) (fun _ hm ↦
      coeff_polyOfVec_mul_ge x y hm)).symm
  conv_rhs => rw [hdecomp, finset_sum_modByMonic Finset.univ _ hμm, Polynomial.finsetSum_coeff]
  have hterm : ∀ m : Fin (2 * d),
      ((Polynomial.C ((polyOfVec x * polyOfVec y).coeff m.val) *
          Polynomial.X ^ m.val) %ₘ μ).coeff j.val =
        (polyOfVec x * polyOfVec y).coeff m.val * (Polynomial.X ^ m.val %ₘ μ).coeff j.val := by
    intro m; rw [c_mul_modByMonic_zmod2, Polynomial.coeff_C_mul]
  simp_rw [hterm]
  let S := Finset.univ.filter (fun m : Fin (2 * d) ↦ (Polynomial.X ^ m.val %ₘ μ).coeff j.val = 1)
  let e : modSupport d μ j ≃ S :=
    { toFun := fun m ↦ ⟨m.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩⟩
      invFun := fun m ↦ ⟨m.1, (Finset.mem_filter.mp m.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e (fun m : modSupport d μ j ↦ (polyOfVec x * polyOfVec y).coeff m.1.val)
      (fun m : S ↦ (polyOfVec x * polyOfVec y).coeff m.1.val) (fun _ ↦ rfl),
    Finset.sum_coe_sort S (fun m : Fin (2 * d) ↦ (polyOfVec x * polyOfVec y).coeff m.val),
    eq_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hbit : (Polynomial.X ^ m.val %ₘ μ).coeff j.val = 0 ∨
      (Polynomial.X ^ m.val %ₘ μ).coeff j.val = 1 := by
    generalize (Polynomial.X ^ m.val %ₘ μ).coeff j.val = c
    fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hbit with h0 | h1
  · simp [h0]
  · simp [h1]

private noncomputable def revPoly (k : ℕ) (p : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range (k + 1), Polynomial.C (p.coeff (k - i)) * Polynomial.X ^ i

private lemma coeff_revPoly (k : ℕ) (p : Polynomial (ZMod 2)) (m : ℕ) :
    (revPoly k p).coeff m = if m ≤ k then p.coeff (k - m) else 0 := by
  rw [revPoly, Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m ≤ k
  · rw [ite_eq_left hm, Finset.sum_eq_single m]
    · simp
    · intro i _ hne; exact ite_eq_right (fun heq ↦ hne heq.symm)
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).elim
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi; exact ite_eq_right (fun heq ↦ by omega)

private lemma revPoly_add (k : ℕ) (p q : Polynomial (ZMod 2)) :
    revPoly k (p + q) = revPoly k p + revPoly k q := by
  ext m; simp only [coeff_revPoly, Polynomial.coeff_add]; split_ifs <;> simp

private lemma sum_antidiag_filter_le (a b m : ℕ) (f g : ℕ → ZMod 2)
    (hf : ∀ i, a < i → f i = 0) (hg : ∀ j, b < j → g j = 0) :
    ∑ uv ∈ Finset.antidiagonal m, f uv.1 * g uv.2 =
      ∑ uv ∈ (Finset.antidiagonal m).filter (fun uv : ℕ × ℕ ↦ uv.1 ≤ a ∧ uv.2 ≤ b),
        f uv.1 * g uv.2 := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal m)
    (fun uv : ℕ × ℕ ↦ uv.1 ≤ a ∧ uv.2 ≤ b)]
  have hz : ∑ uv ∈ (Finset.antidiagonal m).filter (fun uv : ℕ × ℕ ↦ ¬ (uv.1 ≤ a ∧ uv.2 ≤ b)),
      f uv.1 * g uv.2 = 0 := by
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    have hn := (Finset.mem_filter.mp huv).2
    by_cases h1 : uv.1 ≤ a
    · rw [hg uv.2 (by omega), mul_zero]
    · rw [hf uv.1 (Nat.lt_of_not_le h1), zero_mul]
  rw [hz, add_zero]

private lemma revPoly_mul (a b : ℕ) (p q : Polynomial (ZMod 2))
    (hp : ∀ i, a < i → p.coeff i = 0) (hq : ∀ j, b < j → q.coeff j = 0) :
    revPoly (a + b) (p * q) = revPoly a p * revPoly b q := by
  ext m; by_cases hm : m ≤ a + b
  · rw [coeff_revPoly, ite_eq_left hm, Polynomial.coeff_mul, Polynomial.coeff_mul,
      sum_antidiag_filter_le a b (a + b - m) p.coeff q.coeff hp hq,
      sum_antidiag_filter_le a b m (revPoly a p).coeff (revPoly b q).coeff
        (fun i hi ↦ by rw [coeff_revPoly, ite_eq_right (by omega)])
        (fun j hj ↦ by rw [coeff_revPoly, ite_eq_right (by omega)])]
    refine Finset.sum_bij (fun uv _ ↦ (a - uv.1, b - uv.2)) ?_ ?_ ?_ ?_
    · intro uv huv; simp only [mem_filter, mem_antidiagonal] at huv ⊢
      exact ⟨by omega, Nat.sub_le a uv.1, Nat.sub_le b uv.2⟩
    · intro u₁ h₁ u₂ h₂ heq; simp only [mem_filter, mem_antidiagonal] at h₁ h₂
      have hf := congrArg Prod.fst heq; have hs := congrArg Prod.snd heq; ext <;> omega
    · intro st hst; simp only [mem_filter, mem_antidiagonal] at hst
      refine ⟨(a - st.1, b - st.2), ?_, Prod.ext (by omega) (by omega)⟩
      simp only [mem_filter, mem_antidiagonal]
      exact ⟨by omega, Nat.sub_le a st.1, Nat.sub_le b st.2⟩
    · intro uv huv; simp only [mem_filter, mem_antidiagonal] at huv
      rw [coeff_revPoly, ite_eq_left (Nat.sub_le a uv.1), coeff_revPoly,
        ite_eq_left (Nat.sub_le b uv.2), Nat.sub_sub_self huv.2.1, Nat.sub_sub_self huv.2.2]
  · rw [coeff_revPoly, ite_eq_right hm, Polynomial.coeff_mul, eq_comm]
    refine Finset.sum_eq_zero fun st hst ↦ ?_
    have hm' := Finset.mem_antidiagonal.mp hst; rw [coeff_revPoly, coeff_revPoly]
    by_cases h1 : st.1 ≤ a
    · rw [ite_eq_left h1, ite_eq_right (by omega), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private noncomputable def barrettInvSum (d : ℕ) (μ : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  ∑ k ∈ Finset.range d, (1 - revPoly d μ) ^ k

private noncomputable def barrettInv (d : ℕ) (μ : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range d, Polynomial.C ((barrettInvSum d μ).coeff i) * Polynomial.X ^ i

private lemma coeff_barrettInv_ge (d : ℕ) (μ : Polynomial (ZMod 2)) {i : ℕ} (hi : d ≤ i) :
    (barrettInv d μ).coeff i = 0 := by
  rw [barrettInv, Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
  exact Finset.sum_eq_zero fun k hk ↦
    ite_eq_right (fun heq ↦ by have := Finset.mem_range.mp hk; omega)

private lemma geom_sum_mul_one_sub {R : Type*} [CommRing R] (B : R) :
    ∀ d : ℕ, (1 - B) * (∑ k ∈ Finset.range d, B ^ k) = 1 - B ^ d
  | 0 => by simp
  | d + 1 => by rw [Finset.sum_range_succ, mul_add, geom_sum_mul_one_sub B d]; ring

private lemma dvd_revPoly_mul_barrettInv_sub_one (d : ℕ) (μ : Polynomial (ZMod 2))
    (hμ : μ.natDegree = d) (hμm : μ.Monic) :
    Polynomial.X ^ d ∣ revPoly d μ * barrettInv d μ - 1 := by
  let A := revPoly d μ; let B := 1 - A; let S := barrettInvSum d μ
  have hA0 : A.coeff 0 = 1 := by
    rw [coeff_revPoly, ite_eq_left (Nat.zero_le d), Nat.sub_zero, ← hμ]; exact hμm
  have hXB : Polynomial.X ∣ B := by rw [Polynomial.X_dvd_iff]; simp [B, hA0]
  have hAS : A * S - 1 = -B ^ d := by
    have h1 := geom_sum_mul_one_sub B d
    rw [show (1 : Polynomial (ZMod 2)) - B = A by simp [B]] at h1
    change A * S = 1 - B ^ d at h1; rw [h1]; ring
  have hSnu : Polynomial.X ^ d ∣ S - barrettInv d μ := by
    rw [Polynomial.X_pow_dvd_iff]; intro i hi
    rw [Polynomial.coeff_sub, barrettInv, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]; rw [Finset.sum_eq_single i]
    · simp [S]
    · intro k _ hne; exact ite_eq_right (fun heq ↦ hne heq.symm)
    · intro hnot; exact (hnot (Finset.mem_range.mpr hi)).elim
  have htot : A * barrettInv d μ - 1 = (A * S - 1) - A * (S - barrettInv d μ) := by ring
  rw [show revPoly d μ * barrettInv d μ - 1 = A * barrettInv d μ - 1 from rfl, htot]
  exact dvd_sub (by rw [hAS]; exact dvd_neg.mpr (pow_dvd_pow_of_dvd hXB d))
    (dvd_mul_of_dvd_right hSnu A)

private noncomputable def barrettS2 {d : ℕ}
    (polyMulGadget : ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin (2 * d)))
    (μ : Polynomial (ZMod 2)) (_hd : d ≠ 0) :
    ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin (2 * d) ⊕ Fin (2 * d)) :=
  ArithCircuit.appendSubst polyMulGadget polyMulGadget
    (Sum.elim (fun i : Fin d ↦ polyMulGadget.outputs ⟨d + (d - 1 - i.val), by omega⟩)
      (fun j : Fin d ↦ .const ((barrettInv d μ).coeff j.val)))

private noncomputable def barrettS3 {d : ℕ}
    (polyMulGadget : ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin (2 * d)))
    (μ : Polynomial (ZMod 2)) (hd : d ≠ 0) :
    ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) ((Fin (2 * d) ⊕ Fin (2 * d)) ⊕ Fin (2 * d)) :=
  let S₂ := barrettS2 polyMulGadget μ hd
  ArithCircuit.appendSubst S₂ polyMulGadget
    (Sum.elim (fun i : Fin d ↦ S₂.outputs (.inr ⟨d - 1 - i.val, by omega⟩))
      (fun j : Fin d ↦ .const ((μ - Polynomial.X ^ d).coeff j.val)))

private def barrettSubLow (d : ℕ) :
    ArithCircuit (ZMod 2) ((Fin (2 * d) ⊕ Fin (2 * d)) ⊕ Fin (2 * d)) (Fin d) where
  size := d
  gates k := .sub (.input (.inl (.inl ⟨k.val, by omega⟩))) (.input (.inr ⟨k.val, by omega⟩))
  outputs j := .gate j

/-- Barrett modular multiplication gadget reducing `(polyOfVec x * polyOfVec y) %ₘ μ` via $3$ calls
to `polyMulGadget` and $d$ bit subtractions. -/
noncomputable def barrettModMulGadget {d : ℕ}
    (polyMulGadget : ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin (2 * d)))
    (μ : Polynomial (ZMod 2)) (_hμ : μ.natDegree = d) (_hμm : μ.Monic) :
    ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin d) :=
  if hd : d = 0 then ArithCircuit.const (fun j ↦ Fin.elim0 (hd ▸ j))
  else ArithCircuit.compose (barrettS3 polyMulGadget μ hd) (barrettSubLow d)

/-- The Barrett modular multiplication gadget uses at most $3$ times the multiplications of
`polyMulGadget`. -/
theorem barrettModMulGadget_mulCount_le {d : ℕ}
    (polyMulGadget : ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin (2 * d)))
    (μ : Polynomial (ZMod 2)) (hμ : μ.natDegree = d) (hμm : μ.Monic) :
    (barrettModMulGadget polyMulGadget μ hμ hμm).mulCount ≤ 3 * polyMulGadget.mulCount := by
  by_cases hd : d = 0
  · simp [barrettModMulGadget, hd]
  · simp only [barrettModMulGadget, dite_eq_right hd, ArithCircuit.mulCount_compose, barrettS3,
      barrettS2, ArithCircuit.mulCount_appendSubst]
    rw [ArithCircuit.mulCount_eq_zero_of_forall (C := barrettSubLow d)
      (fun _ ↦ ArithGate.isMul_sub)]
    omega

/-- The Barrett modular multiplication gadget uses at most $3\,\mathrm{totalCount}(M) + d$ total
bit gates. -/
theorem barrettModMulGadget_totalCount_le {d : ℕ}
    (polyMulGadget : ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin (2 * d)))
    (μ : Polynomial (ZMod 2)) (hμ : μ.natDegree = d) (hμm : μ.Monic) :
    (barrettModMulGadget polyMulGadget μ hμ hμm).totalCount ≤ 3 * polyMulGadget.totalCount + d := by
  by_cases hd : d = 0
  · simp [barrettModMulGadget, hd]
  · simp only [barrettModMulGadget, dite_eq_right hd, ArithCircuit.totalCount_compose, barrettS3,
      barrettS2, ArithCircuit.totalCount_appendSubst]
    rw [ArithCircuit.totalCount_eq_size (barrettSubLow d)]; change _ + d ≤ _; omega

private lemma barrett_quot_rec {d : ℕ} (hd : d ≠ 0) (μ p : Polynomial (ZMod 2))
    (hμ : μ.natDegree = d) (hμm : μ.Monic)
    (hp : ∀ i, 2 * d ≤ i → p.coeff i = 0) :
    (∀ i, d ≤ i → (p %ₘ μ).coeff i = 0) ∧
    (∀ i, d ≤ i → (p /ₘ μ).coeff i = 0) ∧
    (∀ i : Fin d,
      (revPoly (d - 1) (polyOfVec (fun k : Fin d ↦ p.coeff (d + k.val))) *
        barrettInv d μ).coeff (d - 1 - i.val) = (p /ₘ μ).coeff i.val) := by
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  let q := p /ₘ μ; let r := p %ₘ μ; let ν := barrettInv d μ
  have hrdeg : ∀ i, d ≤ i → r.coeff i = 0 := fun i hi ↦ by
    have hlt : r.degree < (i : WithBot ℕ) :=
      calc r.degree < μ.degree := Polynomial.degree_modByMonic_lt p hμm
        _ = (d : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree hμm.ne_zero, hμ]
        _ ≤ i := WithBot.coe_le_coe.mpr hi
    exact Polynomial.coeff_eq_zero_of_degree_lt hlt
  have hqdeg : ∀ i, d ≤ i → q.coeff i = 0 := fun i hi ↦ by
    by_cases hq0 : q = 0
    · simp [hq0]
    · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_; by_contra hle
      have hqmul : (q * μ).natDegree = q.natDegree + d := by
        rw [mul_comm, ← hμ, add_comm]; exact hμm.natDegree_mul' hq0
      have hsub : q * μ = p - r := by
        have h := Polynomial.modByMonic_add_div p μ
        rw [mul_comm] at h; exact eq_sub_of_add_eq' h
      have hzero : (q * μ).coeff (q.natDegree + d) = 0 := by
        rw [hsub, Polynomial.coeff_sub, hp _ (by omega), hrdeg _ (by omega), sub_zero]
      rw [← hqmul] at hzero
      have hlc : (q * μ).leadingCoeff ≠ 0 := by
        rw [mul_comm, Polynomial.leadingCoeff_monic_mul hμm]
        exact Polynomial.leadingCoeff_ne_zero.mpr hq0
      exact hlc hzero
  refine ⟨hrdeg, hqdeg, fun i ↦ ?_⟩
  let p_hi := polyOfVec (fun k : Fin d ↦ p.coeff (d + k.val))
  have hμdeg : ∀ i, d < i → μ.coeff i = 0 := fun i hi ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (hμ ▸ hi)
  have hrev_eq : revPoly (2 * d - 1) p =
      revPoly (d - 1) q * revPoly d μ + revPoly (2 * d - 1) r := by
    have hpqr : p = q * μ + r := by
      rw [mul_comm, add_comm]; exact (Polynomial.modByMonic_add_div p μ).symm
    rw [hpqr, revPoly_add, show 2 * d - 1 = (d - 1) + d by omega,
      revPoly_mul (d - 1) d q μ (fun i hi ↦ hqdeg i (by omega)) hμdeg]
  have hXd1 : Polynomial.X ^ d ∣ revPoly (d - 1) p_hi - revPoly (d - 1) q * revPoly d μ := by
    rw [Polynomial.X_pow_dvd_iff]; intro m hm
    rw [Polynomial.coeff_sub, coeff_revPoly, ite_eq_left (by omega), coeff_polyOfVec,
      dite_eq_left (by omega)]
    have h1 : (revPoly (2 * d - 1) p).coeff m = p.coeff (d + (d - 1 - m)) := by
      rw [coeff_revPoly, ite_eq_left (by omega)]; congr 1; omega
    have h2 : (revPoly (2 * d - 1) r).coeff m = 0 := by
      rw [coeff_revPoly, ite_eq_left (by omega)]; exact hrdeg _ (by omega)
    have h3 := congrArg (fun f : Polynomial (ZMod 2) ↦ f.coeff m) hrev_eq
    rw [h1, Polynomial.coeff_add, h2, add_zero] at h3; rw [h3, sub_self]
  have hXd2 : Polynomial.X ^ d ∣ revPoly (d - 1) p_hi * ν - revPoly (d - 1) q := by
    have hid : revPoly (d - 1) p_hi * ν - revPoly (d - 1) q =
        (revPoly (d - 1) p_hi - revPoly (d - 1) q * revPoly d μ) * ν +
          revPoly (d - 1) q * (revPoly d μ * ν - 1) := by ring
    rw [hid]; exact dvd_add (dvd_mul_of_dvd_left hXd1 ν)
      (dvd_mul_of_dvd_right (dvd_revPoly_mul_barrettInv_sub_one d μ hμ hμm) _)
  have hdvd := (Polynomial.X_pow_dvd_iff.mp hXd2) (d - 1 - i.val) (by omega)
  rw [Polynomial.coeff_sub, sub_eq_zero] at hdvd
  rw [hdvd, coeff_revPoly, ite_eq_left (by omega), show d - 1 - (d - 1 - i.val) = i.val by omega]

/-- Correctness of `barrettModMulGadget`: given any exact degree-$< d$ polynomial multiplication
gadget, computes `(polyOfVec x * polyOfVec y) %ₘ μ`. -/
theorem barrettModMulGadget_eval {d : ℕ}
    (polyMulGadget : ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin (2 * d)))
    (hpoly : ∀ (x y : Fin d → ZMod 2) (k : Fin (2 * d)),
      polyMulGadget.eval (Sum.elim x y) k = (polyOfVec x * polyOfVec y).coeff k.val)
    (μ : Polynomial (ZMod 2)) (hμ : μ.natDegree = d) (hμm : μ.Monic)
    (x y : Fin d → ZMod 2) (j : Fin d) :
    (barrettModMulGadget polyMulGadget μ hμ hμm).eval (Sum.elim x y) j =
      ((polyOfVec x * polyOfVec y) %ₘ μ).coeff j.val := by
  by_cases hd : d = 0
  · exact Fin.elim0 (hd ▸ j)
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    let p := polyOfVec x * polyOfVec y; let q := p /ₘ μ; let r := p %ₘ μ
    let ν := barrettInv d μ; let μ₀ := μ - Polynomial.X ^ d
    obtain ⟨_, hqdeg, hq_rec⟩ := barrett_quot_rec hd μ p hμ hμm
      (fun _ hm ↦ coeff_polyOfVec_mul_ge x y hm)
    let p_hi := polyOfVec (fun k : Fin d ↦ p.coeff (d + k.val))
    have hμdeg : ∀ i, d < i → μ.coeff i = 0 := fun i hi ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt (hμ ▸ hi)
    have hpoly_rev : polyOfVec (fun i : Fin d ↦ p.coeff (d + (d - 1 - i.val))) =
        revPoly (d - 1) p_hi := by
      have h : ∀ i : Fin d,
          p.coeff (d + (d - 1 - i.val)) = (revPoly (d - 1) p_hi).coeff i.val := fun i ↦ by
        rw [coeff_revPoly, ite_eq_left (by omega), coeff_polyOfVec, dite_eq_left (by omega)]
      simp_rw [h]
      exact polyOfVec_coeff_eq_self _ (fun m hm ↦ by rw [coeff_revPoly, ite_eq_right (by omega)])
    have hpoly_nu : polyOfVec (fun j : Fin d ↦ ν.coeff j.val) = ν :=
      polyOfVec_coeff_eq_self ν (fun _ hm ↦ coeff_barrettInv_ge d μ hm)
    have hpoly_q : polyOfVec (fun i : Fin d ↦ q.coeff i.val) = q := polyOfVec_coeff_eq_self q hqdeg
    have hpoly_mu0 : polyOfVec (fun j : Fin d ↦ μ₀.coeff j.val) = μ₀ :=
      polyOfVec_coeff_eq_self μ₀ (fun m hm ↦ by
        by_cases hmd : m = d
        · subst hmd; simp [μ₀, ← hμ, hμm]
        · simp [μ₀, hμdeg m (by omega), Polynomial.coeff_X_pow, hmd])
    have hS2_eval : ∀ k : Fin (2 * d),
        (barrettS2 polyMulGadget μ hd).eval (Sum.elim x y) (.inl k) = p.coeff k.val := fun k ↦ by
      simp [barrettS2, hpoly, p]
    have hS2_inr : ∀ t : Fin (2 * d),
        (barrettS2 polyMulGadget μ hd).eval (Sum.elim x y) (.inr t) =
          (revPoly (d - 1) p_hi * ν).coeff t.val := fun t ↦ by
      have hw : (fun s : Fin d ⊕ Fin d ↦ polyMulGadget.wireVal (Sum.elim x y) le_rfl
          (Sum.elim (fun i : Fin d ↦ polyMulGadget.outputs ⟨d + (d - 1 - i.val), by omega⟩)
            (fun j : Fin d ↦ .const (ν.coeff j.val)) s)) =
          Sum.elim (fun i : Fin d ↦ p.coeff (d + (d - 1 - i.val)))
            (fun j : Fin d ↦ ν.coeff j.val) := by
        ext s; rcases s with i | j <;> simp [← ArithCircuit.eval_def, hpoly, p]
      simp only [barrettS2, ArithCircuit.eval_appendSubst, Sum.elim_inr]
      change polyMulGadget.eval _ t = _; rw [hw, hpoly, hpoly_rev, hpoly_nu]
    have hS3_inl : (barrettS3 polyMulGadget μ hd).eval (Sum.elim x y)
        (.inl (.inl ⟨j.val, by omega⟩)) = p.coeff j.val := by simp [barrettS3, hS2_eval]
    have hS3_inr : (barrettS3 polyMulGadget μ hd).eval (Sum.elim x y) (.inr ⟨j.val, by omega⟩) =
        (q * μ₀).coeff j.val := by
      have hw : (fun s : Fin d ⊕ Fin d ↦
          (barrettS2 polyMulGadget μ hd).wireVal (Sum.elim x y) le_rfl
            (Sum.elim (fun i : Fin d ↦
                (barrettS2 polyMulGadget μ hd).outputs (.inr ⟨d - 1 - i.val, by omega⟩))
              (fun j : Fin d ↦ .const (μ₀.coeff j.val)) s)) =
          Sum.elim (fun i : Fin d ↦ q.coeff i.val) (fun j : Fin d ↦ μ₀.coeff j.val) := by
        ext s; rcases s with i | j
        · simp only [Sum.elim_inl, ← ArithCircuit.eval_def, hS2_inr]; exact hq_rec i
        · simp
      simp only [barrettS3, ArithCircuit.eval_appendSubst, Sum.elim_inr]
      change polyMulGadget.eval _ _ = _; rw [hw, hpoly, hpoly_q, hpoly_mu0]
    have hbar : (barrettModMulGadget polyMulGadget μ hμ hμm).eval (Sum.elim x y) j =
        (barrettSubLow d).eval ((barrettS3 polyMulGadget μ hd).eval (Sum.elim x y)) j := by
      dsimp only [barrettModMulGadget]; rw [dite_eq_right hd, ArithCircuit.eval_compose]
    have hsub_eval : (barrettSubLow d).eval ((barrettS3 polyMulGadget μ hd).eval (Sum.elim x y)) j =
        p.coeff j.val - (q * μ₀).coeff j.val := by
      rw [ArithCircuit.eval_def, ArithCircuit.wireVal_def]; dsimp only [barrettSubLow]
      rw [ArithWire.evalVal_gate, ArithCircuit.gateVal_eq]; simp [hS3_inl, hS3_inr]
    rw [hbar, hsub_eval]
    have hrem : p - q * μ₀ = r + q * Polynomial.X ^ d := by
      conv_lhs => rw [← Polynomial.modByMonic_add_div p μ]
      dsimp only [μ₀, r, q]; ring
    have hjx : (q * Polynomial.X ^ d).coeff j.val = 0 := by
      rw [mul_comm, Polynomial.coeff_X_pow_mul']; exact dite_eq_right (Nat.not_le.mpr j.isLt)
    rw [← Polynomial.coeff_sub, hrem, Polynomial.coeff_add, hjx, add_zero]

/-- Bridge connecting any modular-reduction gadget `G` modulo `μ` to `lowerToBitCircuit` over a
power basis `b i = α ^ i.val` with `Polynomial.aeval α μ = 0`. -/
theorem mulGadget_of_modMulGadget {K : Type*} {d : ℕ} [CommRing K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin d) (ZMod 2) K) (α : K) (hba : ∀ i : Fin d, b i = α ^ i.val)
    (μ : Polynomial (ZMod 2)) (hμ : μ.natDegree = d) (hμm : μ.Monic)
    (hα : Polynomial.aeval α μ = 0)
    (G : ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin d))
    (hG : ∀ (x y : Fin d → ZMod 2) (j : Fin d),
      G.eval (Sum.elim x y) j = ((polyOfVec x * polyOfVec y) %ₘ μ).coeff j.val)
    (x y : Fin d → ZMod 2) (j : Fin d) :
    G.eval (Sum.elim x y) j = b.repr ((∑ i, x i • b i) * (∑ i, y i • b i)) j := by
  have haeval : ∀ z : Fin d → ZMod 2, Polynomial.aeval α (polyOfVec z) = ∑ i, z i • b i := by
    intro z
    simp only [polyOfVec_def, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Algebra.smul_def, hba i]
  have hmod : Polynomial.aeval α ((polyOfVec x * polyOfVec y) %ₘ μ) =
      (∑ i, x i • b i) * (∑ i, y i • b i) := by
    have hdiv := Polynomial.modByMonic_add_div (polyOfVec x * polyOfVec y) μ
    have h := congrArg (Polynomial.aeval α) hdiv
    simp only [map_add, map_mul, hα, zero_mul, add_zero] at h
    rw [h, haeval x, haeval y]
  have hr : (polyOfVec x * polyOfVec y) %ₘ μ =
      polyOfVec (fun k : Fin d ↦ ((polyOfVec x * polyOfVec y) %ₘ μ).coeff k.val) :=
    (polyOfVec_coeff_eq_self _ fun m hm ↦ by
      have hlt : ((polyOfVec x * polyOfVec y) %ₘ μ).degree < (m : WithBot ℕ) :=
        calc ((polyOfVec x * polyOfVec y) %ₘ μ).degree < μ.degree :=
              Polynomial.degree_modByMonic_lt _ hμm
          _ = (d : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree hμm.ne_zero, hμ]
          _ ≤ m := WithBot.coe_le_coe.mpr hm
      exact Polynomial.coeff_eq_zero_of_degree_lt hlt).symm
  rw [← hmod, hr, haeval, b.repr_sum_self]; exact hG x y j

end PolynomialAndModularGadgets

end Papers.arxiv_2505_03101

end
