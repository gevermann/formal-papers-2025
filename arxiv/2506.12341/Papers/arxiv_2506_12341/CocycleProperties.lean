module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge A. Guccione, Juan J. Guccione,
   Christian Valqui, "Cohomology of linear cycle sets when the adjoint group is finite abelian",
   arXiv:2506.12341, https://arxiv.org/abs/2506.12341, DOI:
   https://doi.org/10.1016/j.jalgebra.2026.05.001. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12341.CochainComplex

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Properties of Cocycles and Recursive Cocycle Evaluation

Additive and multiplicative cyclic-summand bases, $\alpha$-quasi-linearity in the second variable
and horizontal $2$-cocycle conditions, structural dependencies and order relations for cocycles
$(\alpha, -f)$ when $(H, \times)$ is finite abelian, multiplicative cocycle equivalence, and
recursive product evaluation formulas.

## Main declarations

- `addBasis`, `sum_zmod_val_smul_addBasis`, `mulBasis`, `mulBasis_pow_eq_one`, `mulShift`,
  `segProd`, `mulFactor`: additive and multiplicative cyclic-summand bases, multiplicative shift
  $\bar{h}_\ell = h^{\times(\ell+1)} - h$, and segment products.
- `IsAlphaQuasiLinear`, `IsHorizontalCocycleCond`,
  `stdSymmCocycleOn_pair_neg_mem_twoCocycles_iff`: characterization of total $2$-cocycles
  $(\alpha_{\gamma_1, \dots, \gamma_n}, -f)$ via $\alpha$-quasi-linearity and the horizontal
  cocycle identity.
- `isAlphaQuasiLinear_nsmul_addBasis`, `isAlphaQuasiLinear_sum_addBasis`,
  `isAlphaQuasiLinear_d_nsmul_addBasis_eq_zero`, `quasiLinearEval`,
  `isAlphaQuasiLinear_apply_eq_quasiLinearEval`, `isAlphaQuasiLinear_apply_eq_of_addBasis`:
  dependency of $f(h, -)$ on $\gamma$ and $f(h, e_i)$.
- `sigma_mulShift`, `sigma_pow_succ`, `horizontalCocycleCond_pow_left`, `powQuasiLinearEval`,
  `mem_twoCocycles_pow_left_eq`, `mem_twoCocycles_pow_left_eq_of_addBasis`,
  `isHorizontalCocycleCond_iff_mul`, `ppal1Eval`, `mem_twoCocycles_eq_ppal1Eval`,
  `mem_twoCocycles_eq_of_mulBasis_addBasis`, `mem_twoCocycles_mulBasis_order_eq`:
  power expansion, linear determination by $\gamma$ and $f(a_j, e_i)$, and cyclic order
  relations.
- `isAlphaQuasiLinear_sum_nsmul_addBasis`, `horizontalCocycleCond_segProd`,
  `calculoDeF1PaperRaw`, `exists_counterexample_calculoDeF1PaperRaw_ne`, plus nontrivial
  positive and negative witnesses for `IsAlphaQuasiLinear` and `IsHorizontalCocycleCond`.

## Source correspondence

From `Coh_Linear_Cycle_Sets_Adjoint_Group_Finite_Abelian_21-09-25.tex`:
- Section 2.2.1 (`\label{Properties of cocycles}`, lines 661–800):
  - `[2.6]`, `[2.7]`:
    `IsAlphaQuasiLinear`, `IsHorizontalCocycleCond`,
    `stdSymmCocycleOn_pair_neg_mem_twoCocycles_iff`.
  - Proposition (`\label{dependencia de f}`, `[2.8]`–`[2.10]`):
    `isAlphaQuasiLinear_nsmul_addBasis`, `isAlphaQuasiLinear_sum_addBasis`,
    `isAlphaQuasiLinear_d_nsmul_addBasis_eq_zero`.
  - Corollary:
    `quasiLinearEval`, `isAlphaQuasiLinear_apply_eq_quasiLinearEval`,
    `isAlphaQuasiLinear_apply_eq_of_addBasis`.
  - Lemma (`\label{para b ele}`, `[2.11]`): `mulShift`, `sigma_mulShift`, `sigma_pow_succ`.
  - Proposition (`\label{delta nos da times}`, `[2.12]`): `horizontalCocycleCond_pow_left`.
  - Corollary: `powQuasiLinearEval`,
    `mem_twoCocycles_pow_left_eq`, `mem_twoCocycles_pow_left_eq_of_addBasis`.
  - Theorem (`\label{ppal1}`, `[2.13]`): `ppal1Eval`, `mem_twoCocycles_eq_ppal1Eval`,
    `mem_twoCocycles_eq_of_mulBasis_addBasis`, `mem_twoCocycles_mulBasis_order_eq`.
  - Proposition: `isHorizontalCocycleCond_iff_mul`.
- Section 2.3 (`\label{subsection 2.3}`, lines 1219–1250):
  - `[2.25]`: `isAlphaQuasiLinear_sum_nsmul_addBasis`.
  - Proposition: `horizontalCocycleCond_segProd`.

## Formalization Notes

- In Proposition `\label{calculo de f 1}` (line 1237), the third sum is printed with a `+` sign
  instead of a `-` sign (despite line 1247 in its proof carrying `-`). The repaired formula with
  `-` is proved in `horizontalCocycleCond_segProd`, `calculoDeF1PaperRaw` transcribes the printed
  `+` expression literally, and `exists_counterexample_calculoDeF1PaperRaw_ne` refutes the raw
  identity on $H = \mathrm{TrivialLeftBrace}(\mathbb{Z}/3\mathbb{Z})$ and
  $I = \mathbb{Z}/9\mathbb{Z} \times \mathbb{Z}/9\mathbb{Z}$ at $\ell = 3$, $h = (1, 1, 1)$,
  $m = 1$ (where `(0, 0) ≠ (6, 0)`).
-/

@[expose] public section

open YangBaxter.CycleSet (sigma)

namespace Papers.arxiv_2506_12341

section Helpers

private lemma sigma_zero_left {A : Type*} [LeftBrace A] (b : A) : sigma (0 : A) b = b := by
  rw [LeftBrace.sigma_apply, ← LeftBrace.one_eq_zero, inv_one, LeftBrace.lambda_one_apply]
private lemma sigma_zero_right {A : Type*} [LeftBrace A] (a : A) : sigma a (0 : A) = 0 := by
  rw [LeftBrace.sigma_apply, map_zero]
private lemma sigma_mul {A : Type*} [LeftBrace A] (a b c : A) :
    sigma (a * b) c = sigma b (sigma a c) := by
  rw [LeftBrace.sigma_apply, LeftBrace.sigma_apply, LeftBrace.sigma_apply, mul_inv_rev,
    LeftBrace.lambda_mul_apply]
private lemma sigma_nsmul {A : Type*} [LeftBrace A] (h : A) (k : ℕ) (l : A) :
    sigma h (k • l) = k • sigma h l :=
  map_nsmul (AddMonoidHom.mk' (sigma h) (LeftBrace.sigma_add_right h)) k l
private lemma sigma_sum {A ι : Type*} [LeftBrace A] (h : A) (s : Finset ι) (g : ι → A) :
    sigma h (∑ i ∈ s, g i) = ∑ i ∈ s, sigma h (g i) :=
  map_sum (AddMonoidHom.mk' (sigma h) (LeftBrace.sigma_add_right h)) g s
private lemma eq_of_sub_eq {A : Type*} [AddCommGroup A] {a b c d : A} (h : c = d)
    (hab : a - b = d - c) : a = b := sub_eq_zero.mp (hab.trans (sub_eq_zero.mpr h.symm))
private lemma sum_range_eq_add_zero {I : Type*} [AddCommMonoid I] {ℓ : ℕ} (h1 : 1 ≤ ℓ)
    (g : ℕ → I) :
    ∑ j ∈ Finset.range ℓ, g j = (∑ j ∈ Finset.range (ℓ - 1), g (j + 1)) + g 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact Finset.sum_range_succ' g k
end Helpers

section BasisAndCocycleCond
/-- Additive cyclic-summand basis element $e_i := e_{\mathrm{add}}(\mathrm{single}_i(1)) \in H$
along $e_{\mathrm{add}} : (\prod_{i : \mathrm{Fin}\,n} \mathbb{Z}/d_i\mathbb{Z}) \simeq_+ H$. -/
def addBasis {H : Type*} [AddCommMonoid H] {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (i : Fin n) : H :=
  eAdd (Pi.single i (1 : ZMod (d i)))
/-- Definitional equality for `addBasis`. -/
theorem addBasis_def {H : Type*} [AddCommMonoid H] {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) :
    addBasis eAdd = fun i ↦ eAdd (Pi.single i (1 : ZMod (d i))) := rfl
@[simp, grind =]
theorem addBasis_apply {H : Type*} [AddCommMonoid H] {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (i : Fin n) :
    addBasis eAdd i = eAdd (Pi.single i (1 : ZMod (d i))) := rfl
private lemma nsmul_addBasis_eq {H : Type*} [AddCommMonoid H] {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (k : ℕ) (i : Fin n) :
    k • addBasis eAdd i = eAdd (Pi.single i (k : ZMod (d i))) := by
  apply eAdd.symm.injective
  rw [addBasis_apply, map_nsmul, eAdd.symm_apply_apply, eAdd.symm_apply_apply]
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp [hj]
private lemma d_nsmul_addBasis {H : Type*} [AddCommMonoid H] {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (i : Fin n) : d i • addBasis eAdd i = 0 := by
  rw [nsmul_addBasis_eq, ZMod.natCast_self, Pi.single_zero, map_zero]
/-- Decomposition of any $h \in H$ in the additive cyclic-summand basis `addBasis eAdd` when
$d_i \ge 2$ for all $i$. -/
theorem sum_zmod_val_smul_addBasis {H : Type*} [AddCommMonoid H] {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i) (h : H) :
    h = ∑ i : Fin n, (eAdd.symm h i).val • addBasis eAdd i := by
  apply eAdd.symm.injective; rw [map_sum]; ext j; rw [Finset.sum_apply]
  have hterm : ∀ i : Fin n, eAdd.symm ((eAdd.symm h i).val • addBasis eAdd i) j =
      if i = j then eAdd.symm h j else 0 := fun i ↦ by
    have : NeZero (d i) := ⟨by have := hd i; omega⟩
    rw [nsmul_addBasis_eq, eAdd.symm_apply_apply, ZMod.natCast_zmod_val]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  simp_rw [hterm]; simp
/-- Multiplicative cyclic-summand basis element
$a_j := e_{\mathrm{mul}}(\mathrm{mulSingle}_j(\mathrm{ofAdd}(1))) \in H$ along
$e_{\mathrm{mul}} : (\prod_{j : \mathrm{Fin}\,s} \mathbb{Z}/r_j\mathbb{Z}) \simeq_* H$. -/
def mulBasis {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (j : Fin s) : H :=
  eMul (Pi.mulSingle j (Multiplicative.ofAdd (1 : ZMod (r j))))
/-- Definitional equality for `mulBasis`. -/
theorem mulBasis_def {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) :
    mulBasis eMul = fun j ↦ eMul (Pi.mulSingle j (Multiplicative.ofAdd (1 : ZMod (r j)))) := rfl
@[simp, grind =]
theorem mulBasis_apply {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (j : Fin s) :
    mulBasis eMul j = eMul (Pi.mulSingle j (Multiplicative.ofAdd (1 : ZMod (r j)))) := rfl
/-- Each multiplicative generator `mulBasis eMul j` satisfies `a_j ^ r_j = 1`. -/
theorem mulBasis_pow_eq_one {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (j : Fin s) :
    mulBasis eMul j ^ r j = 1 := by
  rw [mulBasis_apply, ← map_pow]
  have h1 : (Pi.mulSingle (M := fun k ↦ Multiplicative (ZMod (r k))) j
      (Multiplicative.ofAdd (1 : ZMod (r j)))) ^ r j = 1 := by
    ext k; by_cases hkj : k = j
    · subst hkj; simp [← ofAdd_nsmul]
    · simp [Pi.mulSingle_eq_of_ne hkj]
  rw [h1, map_one]
/-- Multiplicative shift $\bar{h}_\ell := h^{\times (\ell + 1)} - h$ in a left brace $H$. -/
def mulShift {H : Type*} [LeftBrace H] (h : H) (ℓ : ℕ) : H := h ^ (ℓ + 1) - h
/-- Definitional equality for `mulShift`. -/
theorem mulShift_def {H : Type*} [LeftBrace H] (h : H) (ℓ : ℕ) :
    mulShift h ℓ = h ^ (ℓ + 1) - h := rfl
@[simp, grind =]
theorem mulShift_apply {H : Type*} [LeftBrace H] (h : H) (ℓ : ℕ) :
    mulShift h ℓ = h ^ (ℓ + 1) - h := rfl
/-- Ordered segment product $h(a) \times h(a + 1) \times \cdots \times h(b - 1)$ in any monoid
(equal to $1$ when $b \le a$). -/
def segProd {H : Type*} [Monoid H] (h : ℕ → H) (a b : ℕ) : H :=
  ((List.range (b - a)).map (fun t ↦ h (a + t))).prod
/-- Definitional equality for `segProd`. -/
theorem segProd_def {H : Type*} [Monoid H] (h : ℕ → H) (a b : ℕ) :
    segProd h a b = ((List.range (b - a)).map (fun t ↦ h (a + t))).prod := rfl
@[simp, grind =]
theorem segProd_of_le {H : Type*} [Monoid H] (h : ℕ → H) {a b : ℕ} (hle : b ≤ a) :
    segProd h a b = 1 := by simp [segProd, Nat.sub_eq_zero_of_le hle]
/-- Extending a segment product on the right by one factor. -/
theorem segProd_succ_right {H : Type*} [Monoid H] (h : ℕ → H) {a b : ℕ} (hle : a ≤ b) :
    segProd h a (b + 1) = segProd h a b * h b := by
  rw [segProd_def, segProd_def, show b + 1 - a = (b - a) + 1 by omega, List.range_succ,
    List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
    Nat.add_sub_of_le hle]
private lemma segProd_add_eq_mul {H : Type*} [Monoid H] (h : ℕ → H) {a b c : ℕ} (hab : a ≤ b)
    (hbc : b ≤ c) : segProd h a c = segProd h a b * segProd h b c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hbc
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, segProd_succ_right h (by omega), segProd_succ_right h (by omega),
      ih (by omega), mul_assoc]
/-- Peeling off the leftmost factor of a non-empty segment product. -/
theorem segProd_succ_left {H : Type*} [Monoid H] (h : ℕ → H) {a b : ℕ} (hlt : a < b) :
    segProd h a b = h a * segProd h (a + 1) b := by
  rw [segProd_add_eq_mul h (Nat.le_succ a) hlt, segProd_succ_right h le_rfl,
    segProd_of_le h le_rfl, one_mul]
private lemma segProd_shift {H : Type*} [Monoid H] (h : ℕ → H) (a b : ℕ) :
    segProd (fun t ↦ h (t + 1)) a b = segProd h (a + 1) (b + 1) := by
  rw [segProd_def, segProd_def, show b + 1 - (a + 1) = b - a by omega]
  congr 1; refine List.map_congr_left fun t _ ↦ ?_; rw [Nat.add_right_comm]
/-- $j$-th multiplicative cyclic factor $a_j^{k_j}$ of $h \in H$ along `eMul` (and $1$ for
$j \ge s$). -/
def mulFactor {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (h : H) (j : ℕ) : H :=
  if hj : j < s then mulBasis eMul ⟨j, hj⟩ ^ ((eMul.symm h ⟨j, hj⟩).toAdd).val else 1
/-- Definitional equality for `mulFactor`. -/
theorem mulFactor_def {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (h : H) :
    mulFactor eMul h = fun j ↦
      if hj : j < s then mulBasis eMul ⟨j, hj⟩ ^ ((eMul.symm h ⟨j, hj⟩).toAdd).val else 1 := rfl
@[simp, grind =]
theorem mulFactor_apply_lt {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (h : H) {j : ℕ} (hj : j < s) :
    mulFactor eMul h j = mulBasis eMul ⟨j, hj⟩ ^ ((eMul.symm h ⟨j, hj⟩).toAdd).val :=
  dite_eq_left_of_eq_true (eq_true hj)
/-- Predicate that $f : H \times H \to I$ is **$\alpha$-quasi-linear in the second variable**:
$f(h, l + m) = f(h, l) + f(h, m) + \alpha(\sigma_h(l), \sigma_h(m)) -
h \blackdiamond \alpha(l, m)$. -/
def IsAlphaQuasiLinear {H I : Type*} [Add H] [YangBaxter.CycleSet H] [AddCommGroup I]
    (bd : H → I → I) (α f : H × H → I) : Prop :=
  ∀ h l m : H, f (h, l + m) = f (h, l) + f (h, m) + α (sigma h l, sigma h m) - bd h (α (l, m))
/-- Definitional equality for `IsAlphaQuasiLinear`. -/
theorem isAlphaQuasiLinear_def {H I : Type*} [Add H] [YangBaxter.CycleSet H] [AddCommGroup I]
    (bd : H → I → I) (α f : H × H → I) :
    IsAlphaQuasiLinear bd α f =
      (∀ h l m : H,
        f (h, l + m) = f (h, l) + f (h, m) + α (sigma h l, sigma h m) - bd h (α (l, m))) := rfl
@[simp, grind =]
theorem isAlphaQuasiLinear_iff {H I : Type*} [Add H] [YangBaxter.CycleSet H] [AddCommGroup I]
    (bd : H → I → I) (α f : H × H → I) :
    IsAlphaQuasiLinear bd α f ↔
      ∀ h l m : H,
        f (h, l + m) = f (h, l) + f (h, m) + α (sigma h l, sigma h m) - bd h (α (l, m)) :=
  Iff.rfl
/-- Horizontal $2$-cocycle identity $(\partial_{\mathrm{h}}^{21} + D_{11}^{21})(f) =
D_{02}^{21}(\alpha)$ in additive-cycle form. -/
def IsHorizontalCocycleCond {H I : Type*} [Add H] [YangBaxter.CycleSet H] [AddCommGroup I]
    (bd : H → I → I) (yl : I → H → I) (α f : H × H → I) : Prop :=
  ∀ h l m : H,
    f (h + l, m) = f (sigma h l, sigma h m) + bd (sigma h l) (f (h, m)) +
      yl (bd (sigma h l) (f (h, l))) (sigma (h + l) m) -
      yl (bd (h + l) (α (h, l))) (sigma (h + l) m)
/-- Definitional equality for `IsHorizontalCocycleCond`. -/
theorem isHorizontalCocycleCond_def {H I : Type*} [Add H] [YangBaxter.CycleSet H]
    [AddCommGroup I] (bd : H → I → I) (yl : I → H → I) (α f : H × H → I) :
    IsHorizontalCocycleCond bd yl α f =
      (∀ h l m : H,
        f (h + l, m) = f (sigma h l, sigma h m) + bd (sigma h l) (f (h, m)) +
          yl (bd (sigma h l) (f (h, l))) (sigma (h + l) m) -
          yl (bd (h + l) (α (h, l))) (sigma (h + l) m)) := rfl
@[simp, grind =]
theorem isHorizontalCocycleCond_iff {H I : Type*} [Add H] [YangBaxter.CycleSet H]
    [AddCommGroup I] (bd : H → I → I) (yl : I → H → I) (α f : H × H → I) :
    IsHorizontalCocycleCond bd yl α f ↔
      ∀ h l m : H,
        f (h + l, m) = f (sigma h l, sigma h m) + bd (sigma h l) (f (h, m)) +
          yl (bd (sigma h l) (f (h, l))) (sigma (h + l) m) -
          yl (bd (h + l) (α (h, l))) (sigma (h + l) m) := Iff.rfl

private theorem harrisonTwoCocycles_pair_neg_mem_twoCocycles_iff {H I : Type*} [LeftBrace H]
    [AddCommGroup I] {bd : H → I → I} {yl : I → H → I}
    (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (β : AddGroup.harrisonTwoCocycles H I) (f : AddGroup.pointedTwoCochains H I) :
    (β.1, -f) ∈ twoCocycles hAct ↔
      IsAlphaQuasiLinear bd β.1.1 f.1 ∧ IsHorizontalCocycleCond bd yl β.1.1 f.1 := by
  have hhar : AddGroup.harrisonCoboundary₂ H I β.1 = 0 := AddMonoidHom.mem_ker.mp β.2
  rw [pair_neg_mem_twoCocycles_iff, isAlphaQuasiLinear_iff, isHorizontalCocycleCond_iff]
  refine ⟨fun ⟨_, h12, h21⟩ ↦ ⟨fun h l m ↦ ?_, fun h l m ↦ ?_⟩,
    fun ⟨haql, hhor⟩ ↦ ⟨hhar, ?_, ?_⟩⟩
  · have hpt : (dh12 hAct β.1 : H × H × H → I) (h, l, m) =
        (dv12 H I f : H × H × H → I) (h, l, m) := congrFun (congrArg Subtype.val h12) (h, l, m)
    rw [dh12_apply, dv12_apply] at hpt; exact eq_of_sub_eq hpt (by abel)
  · have hpt : (dhD21 hAct f : H × H × H → I) (h, l, m) =
        (d0221 hAct β.1 : H × H × H → I) (h, l, m) := congrFun (congrArg Subtype.val h21) (h, l, m)
    rw [dhD21_apply, d0221_apply] at hpt; exact eq_of_sub_eq hpt (by abel)
  · ext ⟨h, l, m⟩
    change (dh12 hAct β.1 : H × H × H → I) (h, l, m) = (dv12 H I f : H × H × H → I) (h, l, m)
    rw [dh12_apply, dv12_apply]; exact eq_of_sub_eq (haql h l m) (by abel)
  · ext ⟨h, l, m⟩
    rw [dhD21_apply, d0221_apply]; exact eq_of_sub_eq (hhor h l m) (by abel)

/-- Characterization of total $2$-cocycles $(\alpha_{\gamma_1, \dots, \gamma_n}, -f)$ via
$\alpha$-quasi-linearity in the second variable and the horizontal cocycle identity. -/
theorem stdSymmCocycleOn_pair_neg_mem_twoCocycles_iff {H I : Type*} [LeftBrace H] [AddCommGroup I]
    {bd : H → I → I} {yl : I → H → I} (hAct : LeftBrace.IsExtensionAction H I bd yl)
    {n : ℕ} {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (γ : Fin n → I) (f : AddGroup.pointedTwoCochains H I) :
    ((stdSymmCocycleOn eAdd hd γ).1, -f) ∈ twoCocycles hAct ↔
      IsAlphaQuasiLinear bd (stdSymmCocycleOn eAdd hd γ).1.1 f.1 ∧
        IsHorizontalCocycleCond bd yl (stdSymmCocycleOn eAdd hd γ).1.1 f.1 :=
  harrisonTwoCocycles_pair_neg_mem_twoCocycles_iff hAct (stdSymmCocycleOn eAdd hd γ) f

end BasisAndCocycleCond

section CocycleProperties

variable {H I : Type*} [LeftBrace H] [AddCommGroup I] {bd : H → I → I} {yl : I → H → I}

private lemma isAlphaQuasiLinear_zero_right {α f : H × H → I}
    (hAct : LeftBrace.IsExtensionAction H I bd yl) (hα0 : α (0, 0) = 0)
    (hf : IsAlphaQuasiLinear bd α f) (h : H) : f (h, 0) = 0 := by
  have heq := hf h 0 0
  rw [add_zero, sigma_zero_right, hα0, hAct.bd_zero_right, add_zero, sub_zero] at heq
  exact (add_right_inj (f (h, 0))).mp (by simpa [add_zero] using heq.symm)

private lemma stdSymmCocycleOn_zero_zero {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i) (γ : Fin n → I) :
    (stdSymmCocycleOn eAdd hd γ).1.1 (0, 0) = 0 :=
  ((AddGroup.mem_pointedSymmTwoCochains_iff.mp (stdSymmCocycleOn eAdd hd γ).1.2).1 0).1

/-- Formula `[2.8]` for an $\alpha$-quasi-linear map evaluated at $(h, \lambda e_i)$ with
$0 \le \lambda < d_i$. -/
theorem isAlphaQuasiLinear_nsmul_addBasis (hAct : LeftBrace.IsExtensionAction H I bd yl)
    {n : ℕ} {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    {γ : Fin n → I} {f : H × H → I}
    (hf : IsAlphaQuasiLinear bd (stdSymmCocycleOn eAdd hd γ).1.1 f) (h : H) (i : Fin n)
    {lam : ℕ} (hlam : lam < d i) :
    f (h, lam • addBasis eAdd i) = lam • f (h, addBasis eAdd i) +
      ∑ ℓ ∈ Finset.Ico 1 lam, (stdSymmCocycleOn eAdd hd γ).1.1
        (sigma h (addBasis eAdd i), ℓ • sigma h (addBasis eAdd i)) := by
  induction lam with
  | zero =>
    simp [isAlphaQuasiLinear_zero_right hAct (stdSymmCocycleOn_zero_zero eAdd hd γ) hf h]
  | succ lam ih =>
    rcases eq_or_ne lam 0 with rfl | hlam0
    · simp
    · have h1lam : 1 ≤ lam := Nat.pos_of_ne_zero hlam0
      have hα0 : (stdSymmCocycleOn eAdd hd γ).1.1 (addBasis eAdd i, lam • addBasis eAdd i) = 0 := by
        have : NeZero (d i) := ⟨by have := hd i; omega⟩
        have h1val : (1 : ZMod (d i)).val = 1 := by
          rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hd i; omega)]
        have hlval : (lam : ZMod (d i)).val = lam := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        rw [nsmul_addBasis_eq, addBasis_apply]
        exact stdSymmCocycleOn_apply_single_of_lt eAdd hd γ i (by rw [h1val, hlval]; omega)
      rw [succ_nsmul', hf h (addBasis eAdd i) (lam • addBasis eAdd i), hα0, hAct.bd_zero_right,
        sub_zero, ih (by omega), sigma_nsmul, Finset.sum_Ico_succ_top h1lam, succ_nsmul']; abel

private lemma isAlphaQuasiLinear_sum_filter_addBasis (hAct : LeftBrace.IsExtensionAction H I bd yl)
    {n : ℕ} {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    {γ : Fin n → I} {f : H × H → I}
    (hf : IsAlphaQuasiLinear bd (stdSymmCocycleOn eAdd hd γ).1.1 f) (h : H) (lam : Fin n → ℕ) :
    ∀ m ≤ n, f (h, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), lam i • addBasis eAdd i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), f (h, lam i • addBasis eAdd i) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < m),
          (stdSymmCocycleOn eAdd hd γ).1.1
            (∑ i ∈ Finset.univ.filter (· < k), lam i • sigma h (addBasis eAdd i),
              lam k • sigma h (addBasis eAdd k)) := by
  intro m; induction m with
  | zero =>
    intro _; simp [isAlphaQuasiLinear_zero_right hAct (stdSymmCocycleOn_zero_zero eAdd hd γ) hf h]
  | succ m ih =>
    intro hm
    let k₀ : Fin n := ⟨m, hm⟩
    have hsplit : Finset.univ.filter (fun i : Fin n ↦ i.1 < m + 1) =
        insert k₀ (Finset.univ.filter (fun i : Fin n ↦ i.1 < m)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, k₀]; omega
    have hnotmem : k₀ ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 < m) := by simp [k₀]
    have hfilt : Finset.univ.filter (· < k₀) = Finset.univ.filter (fun i : Fin n ↦ i.1 < m) := by
      ext i; simp [Fin.lt_def, k₀]
    let L : H := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), lam i • addBasis eAdd i
    let R : H := lam k₀ • addBasis eAdd k₀
    have hdisj : ∀ j : Fin n, eAdd.symm R j = 0 ∨ eAdd.symm L j = 0 := fun j ↦ by
      by_cases hjk : j < k₀
      · left; dsimp only [R]; rw [nsmul_addBasis_eq, eAdd.symm_apply_apply,
          Pi.single_eq_of_ne (ne_of_lt hjk)]
      · right; dsimp only [L]; rw [map_sum, Finset.sum_apply]
        exact Finset.sum_eq_zero fun i hi ↦ by
          have him : i < k₀ := by simpa [Fin.lt_def, k₀] using (Finset.mem_filter.mp hi).2
          rw [nsmul_addBasis_eq, eAdd.symm_apply_apply,
            Pi.single_eq_of_ne (lt_of_lt_of_le him (not_lt.mp hjk)).ne']
    have hα0 : (stdSymmCocycleOn eAdd hd γ).1.1 (R, L) = 0 :=
      stdSymmCocycleOn_apply_disjoint eAdd hd γ hdisj
    have hsumR : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), lam i • addBasis eAdd i = L :=
      rfl
    have hsumR' : lam k₀ • addBasis eAdd k₀ = R := rfl
    rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem,
      ← hfilt]
    have hlhs : f (h, lam k₀ • addBasis eAdd k₀ +
          ∑ x ∈ Finset.univ.filter (· < k₀), lam x • addBasis eAdd x) =
        f (h, R + L) :=
      congrArg (fun S ↦ f (h, R + ∑ x ∈ S, lam x • addBasis eAdd x)) hfilt
    have hrhs_sum : ∑ x ∈ Finset.univ.filter (· < k₀), f (h, lam x • addBasis eAdd x) =
        ∑ x ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), f (h, lam x • addBasis eAdd x) :=
      congrArg (∑ x ∈ ·, f (h, lam x • addBasis eAdd x)) hfilt
    rw [hlhs, hf h R L, hα0, hAct.bd_zero_right, sub_zero, hsumR', hrhs_sum, ih (by omega)]
    simp only [L, R, sigma_sum, sigma_nsmul, hfilt]
    rw [show (stdSymmCocycleOn eAdd hd γ).1.1 (lam k₀ • sigma h (addBasis eAdd k₀),
        ∑ x with x.1 < m, lam x • sigma h (addBasis eAdd x)) =
      (stdSymmCocycleOn eAdd hd γ).1.1 (∑ x with x.1 < m, lam x • sigma h (addBasis eAdd x),
        lam k₀ • sigma h (addBasis eAdd k₀)) from
      (AddGroup.mem_pointedSymmTwoCochains_iff.mp (stdSymmCocycleOn eAdd hd γ).1.2).2 _ _]
    abel

/-- Formula `[2.9]` for an $\alpha$-quasi-linear map evaluated at a general linear combination
$\sum_i \lambda_i e_i$. -/
theorem isAlphaQuasiLinear_sum_addBasis (hAct : LeftBrace.IsExtensionAction H I bd yl)
    {n : ℕ} {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    {γ : Fin n → I} {f : H × H → I}
    (hf : IsAlphaQuasiLinear bd (stdSymmCocycleOn eAdd hd γ).1.1 f) (h : H) (lam : Fin n → ℕ) :
    f (h, ∑ i : Fin n, lam i • addBasis eAdd i) = ∑ i : Fin n, f (h, lam i • addBasis eAdd i) +
      ∑ k : Fin n, (stdSymmCocycleOn eAdd hd γ).1.1
        (∑ i ∈ Finset.univ.filter (· < k), lam i • sigma h (addBasis eAdd i),
          lam k • sigma h (addBasis eAdd k)) := by
  have huniv : Finset.univ.filter (fun i : Fin n ↦ i.1 < n) = Finset.univ := by ext i; simp
  simpa only [huniv] using isAlphaQuasiLinear_sum_filter_addBasis hAct eAdd hd hf h lam n le_rfl

/-- Cyclic-order consistency identity `[2.10]` for any $\alpha$-quasi-linear map. -/
theorem isAlphaQuasiLinear_d_nsmul_addBasis_eq_zero
    (hAct : LeftBrace.IsExtensionAction H I bd yl) {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i) {γ : Fin n → I}
    {f : H × H → I} (hf : IsAlphaQuasiLinear bd (stdSymmCocycleOn eAdd hd γ).1.1 f) (h : H)
    (i : Fin n) :
    d i • f (h, addBasis eAdd i) + ∑ ℓ ∈ Finset.Ico 1 (d i),
      (stdSymmCocycleOn eAdd hd γ).1.1 (sigma h (addBasis eAdd i), ℓ • sigma h (addBasis eAdd i)) -
      bd h (γ i) = 0 := by
  have hdi : 2 ≤ d i := hd i
  have hzero : f (h, d i • addBasis eAdd i) = 0 := by
    rw [d_nsmul_addBasis, isAlphaQuasiLinear_zero_right hAct (stdSymmCocycleOn_zero_zero eAdd hd γ)
      hf h]
  have hsplit : d i • addBasis eAdd i = addBasis eAdd i + (d i - 1) • addBasis eAdd i := by
    conv_lhs => rw [← Nat.add_sub_cancel' (by omega : 1 ≤ d i), add_nsmul, one_smul]
  have hαγ : (stdSymmCocycleOn eAdd hd γ).1.1 (addBasis eAdd i, (d i - 1) • addBasis eAdd i) =
      γ i := by
    rw [nsmul_addBasis_eq, addBasis_apply]; exact stdSymmCocycleOn_apply_single_pred eAdd hd γ i
  rw [hsplit, hf h (addBasis eAdd i) ((d i - 1) • addBasis eAdd i), hαγ,
    isAlphaQuasiLinear_nsmul_addBasis hAct eAdd hd hf h i (by omega), sigma_nsmul] at hzero
  have hdi1 : d i = (d i - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ d i)).symm
  rw [hdi1, succ_nsmul', Finset.sum_Ico_succ_top (by omega : 1 ≤ d i - 1), ← hzero]; abel

/-- Explicit $\mathbb{Z}$-linear evaluation map sending $(\gamma, i \mapsto f(h, e_i))$ to $f(h, l)$
for any $\alpha_{\gamma}$-quasi-linear map $f$. -/
def quasiLinearEval {n : ℕ} {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (h l : H) : (Fin n → I) × (Fin n → I) →+ I :=
  AddMonoidHom.mk' (fun p ↦ ∑ i : Fin n, (eAdd.symm l i).val • p.2 i +
    ∑ i : Fin n, ∑ ℓ ∈ Finset.Ico 1 (eAdd.symm l i).val,
      (stdSymmCocycleOn eAdd hd p.1).1.1
        (sigma h (addBasis eAdd i), ℓ • sigma h (addBasis eAdd i)) +
    ∑ k : Fin n, (stdSymmCocycleOn eAdd hd p.1).1.1
      (∑ i ∈ Finset.univ.filter (· < k), (eAdd.symm l i).val • sigma h (addBasis eAdd i),
        (eAdd.symm l k).val • sigma h (addBasis eAdd k))) fun p q ↦ by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, AddSubgroup.coe_add, smul_add,
      Finset.sum_add_distrib]; abel
@[simp, grind =]
theorem quasiLinearEval_apply {n : ℕ} {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (h l : H) (p : (Fin n → I) × (Fin n → I)) :
    quasiLinearEval eAdd hd h l p = ∑ i : Fin n, (eAdd.symm l i).val • p.2 i +
      ∑ i : Fin n, ∑ ℓ ∈ Finset.Ico 1 (eAdd.symm l i).val,
        (stdSymmCocycleOn eAdd hd p.1).1.1
          (sigma h (addBasis eAdd i), ℓ • sigma h (addBasis eAdd i)) +
      ∑ k : Fin n, (stdSymmCocycleOn eAdd hd p.1).1.1
        (∑ i ∈ Finset.univ.filter (· < k), (eAdd.symm l i).val • sigma h (addBasis eAdd i),
          (eAdd.symm l k).val • sigma h (addBasis eAdd k)) := rfl

/-- Definitional equality for `quasiLinearEval`. -/
theorem quasiLinearEval_def {n : ℕ} {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (h l : H) :
    (quasiLinearEval (I := I) eAdd hd h l : (Fin n → I) × (Fin n → I) → I) = fun p ↦
      ∑ i : Fin n, (eAdd.symm l i).val • p.2 i +
        ∑ i : Fin n, ∑ ℓ ∈ Finset.Ico 1 (eAdd.symm l i).val,
          (stdSymmCocycleOn eAdd hd p.1).1.1
            (sigma h (addBasis eAdd i), ℓ • sigma h (addBasis eAdd i)) +
        ∑ k : Fin n, (stdSymmCocycleOn eAdd hd p.1).1.1
          (∑ i ∈ Finset.univ.filter (· < k), (eAdd.symm l i).val • sigma h (addBasis eAdd i),
            (eAdd.symm l k).val • sigma h (addBasis eAdd k)) := rfl

/-- Explicit linear formula expressing $f(h, l)$ via `quasiLinearEval` for any
$\alpha_{\gamma}$-quasi-linear map $f$. -/
theorem isAlphaQuasiLinear_apply_eq_quasiLinearEval
    (hAct : LeftBrace.IsExtensionAction H I bd yl) {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i) {γ : Fin n → I}
    {f : H × H → I} (hf : IsAlphaQuasiLinear bd (stdSymmCocycleOn eAdd hd γ).1.1 f) (h l : H) :
    f (h, l) = quasiLinearEval eAdd hd h l (γ, fun i ↦ f (h, addBasis eAdd i)) := by
  conv_lhs => rw [sum_zmod_val_smul_addBasis eAdd hd l]
  rw [isAlphaQuasiLinear_sum_addBasis hAct eAdd hd hf h (fun i ↦ (eAdd.symm l i).val),
    quasiLinearEval_apply]
  have hterm : ∀ i : Fin n, f (h, (eAdd.symm l i).val • addBasis eAdd i) =
      (eAdd.symm l i).val • f (h, addBasis eAdd i) +
        ∑ ℓ ∈ Finset.Ico 1 (eAdd.symm l i).val, (stdSymmCocycleOn eAdd hd γ).1.1
          (sigma h (addBasis eAdd i), ℓ • sigma h (addBasis eAdd i)) := fun i ↦ by
    have : NeZero (d i) := ⟨by have := hd i; omega⟩
    exact isAlphaQuasiLinear_nsmul_addBasis hAct eAdd hd hf h i (ZMod.val_lt _)
  simp_rw [hterm, Finset.sum_add_distrib]

/-- Uniqueness for Corollary `\label{coro de dependencia de f}`: two $\alpha_\gamma$-quasi-linear
maps agreeing on $(h, e_i)$ for all $i$ agree at $(h, l)$. -/
theorem isAlphaQuasiLinear_apply_eq_of_addBasis
    (hAct : LeftBrace.IsExtensionAction H I bd yl) {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i) {γ : Fin n → I}
    {f₁ f₂ : H × H → I} (hf₁ : IsAlphaQuasiLinear bd (stdSymmCocycleOn eAdd hd γ).1.1 f₁)
    (hf₂ : IsAlphaQuasiLinear bd (stdSymmCocycleOn eAdd hd γ).1.1 f₂) {h : H}
    (hagree : ∀ i : Fin n, f₁ (h, addBasis eAdd i) = f₂ (h, addBasis eAdd i)) (l : H) :
    f₁ (h, l) = f₂ (h, l) := by
  rw [isAlphaQuasiLinear_apply_eq_quasiLinearEval hAct eAdd hd hf₁,
    isAlphaQuasiLinear_apply_eq_quasiLinearEval hAct eAdd hd hf₂, funext hagree]

/-- Lemma `\label{para b ele}` (first part of `[2.11]`): $\sigma_h(\bar{h}_\ell) = h^{\times \ell}$.
-/
theorem sigma_mulShift (h : H) (ℓ : ℕ) : sigma h (mulShift h ℓ) = h ^ ℓ := by
  rw [mulShift_apply, LeftBrace.sigma_apply, sub_eq_add_neg, add_comm,
    ← LeftBrace.inv_mul_eq_lambda_inv_neg_add, pow_succ', inv_mul_cancel_left]

/-- Lemma `\label{para b ele}` (second part of `[2.11]`):
$\sigma_{h^{\times (\ell + 1)}}(m) = \sigma_{h + \bar{h}_\ell}(m) =
\sigma_{h^{\times \ell}}(\sigma_h(m))$. -/
theorem sigma_pow_succ (h m : H) (ℓ : ℕ) :
    sigma (h ^ (ℓ + 1)) m = sigma (h + mulShift h ℓ) m ∧
      sigma (h + mulShift h ℓ) m = sigma (h ^ ℓ) (sigma h m) := by
  have hsum : h + mulShift h ℓ = h ^ (ℓ + 1) := by rw [mulShift_apply, add_sub_cancel]
  exact ⟨by rw [hsum], by rw [LeftBrace.sigma_add_left, sigma_mulShift]⟩

/-- Proposition `\label{delta nos da times}` (`[2.12]`): expansion of $f(h^{\times k}, m)$ under
the horizontal cocycle identity when $f(0, -) = 0$. -/
theorem horizontalCocycleCond_pow_left (hAct : LeftBrace.IsExtensionAction H I bd yl)
    {α f : H × H → I} (hf : IsHorizontalCocycleCond bd yl α f) (hf0 : ∀ y : H, f (0, y) = 0)
    (k : ℕ) (h m : H) :
    f (h ^ k, m) =
      ∑ ℓ ∈ Finset.range k, bd (h ^ (k - ℓ - 1)) (f (h, sigma (h ^ ℓ) m)) +
      ∑ ℓ ∈ Finset.Ico 1 k, yl (bd (h ^ ℓ) (f (h, mulShift h ℓ))) (sigma (h ^ k) m) -
      ∑ ℓ ∈ Finset.Ico 1 k, yl (bd (h ^ (ℓ + 1)) (α (h, mulShift h ℓ))) (sigma (h ^ k) m) := by
  induction k generalizing m with
  | zero => rw [pow_zero, LeftBrace.one_eq_zero, hf0 m]; simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [zero_add, pow_one, Finset.range_one, Finset.sum_singleton, tsub_self, pow_zero,
        Finset.Ico_self, Finset.sum_empty, add_zero, sub_zero]
      rw [LeftBrace.one_eq_zero, hAct.bd_zero_left, sigma_zero_left]
    · have h1k : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hsum : h + mulShift h k = h ^ (k + 1) := by rw [mulShift_apply, add_sub_cancel]
      have hhor := hf h (mulShift h k) m
      rw [(sigma_pow_succ h m k).2, hsum, sigma_mulShift] at hhor
      rw [hhor, ih (sigma h m)]
      have hs1 : ∑ ℓ ∈ Finset.range (k + 1), bd (h ^ (k + 1 - ℓ - 1)) (f (h, sigma (h ^ ℓ) m)) =
          (∑ ℓ ∈ Finset.range k, bd (h ^ (k - ℓ - 1)) (f (h, sigma (h ^ ℓ) (sigma h m)))) +
            bd (h ^ k) (f (h, m)) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_zero]
        rw [LeftBrace.one_eq_zero, sigma_zero_left]
        congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [(sigma_pow_succ h m ℓ).1, (sigma_pow_succ h m ℓ).2]
      have hs2 : ∑ ℓ ∈ Finset.Ico 1 (k + 1),
            yl (bd (h ^ ℓ) (f (h, mulShift h ℓ))) (sigma (h ^ (k + 1)) m) =
          (∑ ℓ ∈ Finset.Ico 1 k,
              yl (bd (h ^ ℓ) (f (h, mulShift h ℓ))) (sigma (h ^ k) (sigma h m))) +
            yl (bd (h ^ k) (f (h, mulShift h k))) (sigma (h ^ k) (sigma h m)) := by
        rw [Finset.sum_Ico_succ_top h1k, (sigma_pow_succ h m k).1, (sigma_pow_succ h m k).2]
      have hs3 : ∑ ℓ ∈ Finset.Ico 1 (k + 1),
            yl (bd (h ^ (ℓ + 1)) (α (h, mulShift h ℓ))) (sigma (h ^ (k + 1)) m) =
          (∑ ℓ ∈ Finset.Ico 1 k,
              yl (bd (h ^ (ℓ + 1)) (α (h, mulShift h ℓ))) (sigma (h ^ k) (sigma h m))) +
            yl (bd (h ^ (k + 1)) (α (h, mulShift h k))) (sigma (h ^ k) (sigma h m)) := by
        rw [Finset.sum_Ico_succ_top h1k, (sigma_pow_succ h m k).1, (sigma_pow_succ h m k).2]
      rw [hs1, hs2, hs3]; abel

/-- Explicit $\mathbb{Z}$-linear evaluation map sending $(\gamma, i \mapsto f(h, e_i))$ to
$f(h^{\times k}, l)$ for any total $2$-cocycle $(\alpha_\gamma, -f)$. -/
def powQuasiLinearEval (hAct : LeftBrace.IsExtensionAction H I bd yl) {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i) (h : H) (k : ℕ) (l : H) :
    (Fin n → I) × (Fin n → I) →+ I :=
  AddMonoidHom.mk' (fun p ↦ ∑ ℓ ∈ Finset.range k,
      bd (h ^ (k - ℓ - 1)) (quasiLinearEval eAdd hd h (sigma (h ^ ℓ) l) p) +
    ∑ ℓ ∈ Finset.Ico 1 k,
      yl (bd (h ^ ℓ) (quasiLinearEval eAdd hd h (mulShift h ℓ) p)) (sigma (h ^ k) l) -
    ∑ ℓ ∈ Finset.Ico 1 k,
      yl (bd (h ^ (ℓ + 1)) ((stdSymmCocycleOn eAdd hd p.1).1.1 (h, mulShift h ℓ)))
        (sigma (h ^ k) l)) fun p q ↦ by
    simp only [map_add, Prod.fst_add, Pi.add_apply, AddSubgroup.coe_add, hAct.bd_add,
      hAct.yl_add_left, Finset.sum_add_distrib]; abel
@[simp, grind =]
theorem powQuasiLinearEval_apply (hAct : LeftBrace.IsExtensionAction H I bd yl) {n : ℕ}
    {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i) (h : H)
    (k : ℕ) (l : H) (p : (Fin n → I) × (Fin n → I)) :
    powQuasiLinearEval hAct eAdd hd h k l p =
      ∑ ℓ ∈ Finset.range k,
        bd (h ^ (k - ℓ - 1)) (quasiLinearEval eAdd hd h (sigma (h ^ ℓ) l) p) +
      ∑ ℓ ∈ Finset.Ico 1 k,
        yl (bd (h ^ ℓ) (quasiLinearEval eAdd hd h (mulShift h ℓ) p)) (sigma (h ^ k) l) -
      ∑ ℓ ∈ Finset.Ico 1 k,
        yl (bd (h ^ (ℓ + 1)) ((stdSymmCocycleOn eAdd hd p.1).1.1 (h, mulShift h ℓ)))
          (sigma (h ^ k) l) := rfl

/-- Definitional equality for `powQuasiLinearEval`. -/
theorem powQuasiLinearEval_def (hAct : LeftBrace.IsExtensionAction H I bd yl) {n : ℕ}
    {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i) (h : H)
    (k : ℕ) (l : H) :
    (powQuasiLinearEval hAct eAdd hd h k l : (Fin n → I) × (Fin n → I) → I) =
      fun p ↦ powQuasiLinearEval hAct eAdd hd h k l p := rfl

/-- Corollary `\label{coro de delta nos da times}`: linear evaluation of $f(h^{\times k}, l)$
from $(\gamma, i \mapsto f(h, e_i))$ for a total $2$-cocycle $(\alpha_\gamma, -f)$. -/
theorem mem_twoCocycles_pow_left_eq {hAct : LeftBrace.IsExtensionAction H I bd yl} {n : ℕ}
    {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    {γ : Fin n → I} {f : AddGroup.pointedTwoCochains H I}
    (hcoc : ((stdSymmCocycleOn eAdd hd γ).1, -f) ∈ twoCocycles hAct)
    (h : H) (k : ℕ) (l : H) :
    f.1 (h ^ k, l) =
      powQuasiLinearEval hAct eAdd hd h k l (γ, fun i ↦ f.1 (h, addBasis eAdd i)) := by
  obtain ⟨haql, hhor⟩ := (stdSymmCocycleOn_pair_neg_mem_twoCocycles_iff hAct eAdd hd γ f).mp hcoc
  have hf0 : ∀ y : H, f.1 (0, y) = 0 := fun y ↦ (AddGroup.mem_pointedTwoCochains_iff.mp f.2 y).1
  have h1 : ∀ x : H, f.1 (h, x) =
      quasiLinearEval eAdd hd h x (γ, fun i ↦ f.1 (h, addBasis eAdd i)) :=
    fun x ↦ isAlphaQuasiLinear_apply_eq_quasiLinearEval hAct eAdd hd haql h x
  rw [horizontalCocycleCond_pow_left hAct hhor hf0 k h l, powQuasiLinearEval_apply]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; rw [h1]
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; rw [h1]

/-- Uniqueness for Corollary `\label{coro de delta nos da times}`: two cocycles
$(\alpha_\gamma, -f_1)$ and $(\alpha_\gamma, -f_2)$ agreeing on $(h, e_i)$ for all $i$ agree at
$(h^{\times k}, l)$ for all $k, l$. -/
theorem mem_twoCocycles_pow_left_eq_of_addBasis {hAct : LeftBrace.IsExtensionAction H I bd yl}
    {n : ℕ} {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    {γ : Fin n → I} {f₁ f₂ : AddGroup.pointedTwoCochains H I}
    (hcoc₁ : ((stdSymmCocycleOn eAdd hd γ).1, -f₁) ∈ twoCocycles hAct)
    (hcoc₂ : ((stdSymmCocycleOn eAdd hd γ).1, -f₂) ∈ twoCocycles hAct) {h : H}
    (hagree : ∀ i : Fin n, f₁.1 (h, addBasis eAdd i) = f₂.1 (h, addBasis eAdd i))
    (k : ℕ) (l : H) : f₁.1 (h ^ k, l) = f₂.1 (h ^ k, l) := by
  rw [mem_twoCocycles_pow_left_eq eAdd hd hcoc₁, mem_twoCocycles_pow_left_eq eAdd hd hcoc₂,
    funext hagree]

/-- Proposition `\label{equivalencia cociclo con times}`: equivalence between the additive and
multiplicative forms of the horizontal $2$-cocycle identity for arbitrary $\beta, f : H \times H \to
I$. -/
theorem isHorizontalCocycleCond_iff_mul {bd : H → I → I} {yl : I → H → I} {β f : H × H → I} :
    IsHorizontalCocycleCond bd yl β f ↔
      ∀ h l m : H,
        f (h * l, m) = f (l, sigma h m) + bd l (f (h, m)) +
          yl (bd l (f (h, (sigma h).symm l))) (sigma (h * l) m) -
          yl (bd (h * l) (β (h, (sigma h).symm l))) (sigma (h * l) m) := by
  rw [isHorizontalCocycleCond_iff]
  refine ⟨fun hhor h l m ↦ ?_, fun hmul h d m ↦ ?_⟩
  · have hmul : h + (sigma h).symm l = h * l := by
      rw [LeftBrace.sigma_symm_apply, ← LeftBrace.mul_eq_add_lambda]
    simpa only [hmul, Equiv.apply_symm_apply] using hhor h ((sigma h).symm l) m
  · have hsum : h * sigma h d = h + d := by
      rw [LeftBrace.mul_eq_add_lambda, ← LeftBrace.sigma_symm_apply, Equiv.symm_apply_apply]
    simpa only [hsum, Equiv.symm_apply_apply] using hmul h (sigma h d) m

/-- Proposition `\label{calculo de f 1}` (with the repaired `-` sign before the third sum):
expansion of $f(h_0 \times \cdots \times h_{\ell-1}, m)$ for any $f$ satisfying the horizontal
cocycle identity and $f(0, -) = 0$. -/
theorem horizontalCocycleCond_segProd (hAct : LeftBrace.IsExtensionAction H I bd yl)
    {β f : H × H → I} (hf : IsHorizontalCocycleCond bd yl β f) (hf0 : ∀ y : H, f (0, y) = 0)
    (h : ℕ → H) (ℓ : ℕ) (m : H) :
    f (segProd h 0 ℓ, m) =
      ∑ j ∈ Finset.range ℓ, bd (segProd h (j + 1) ℓ) (f (h j, sigma (segProd h 0 j) m)) +
      ∑ j ∈ Finset.range (ℓ - 1),
        yl (bd (segProd h (j + 1) ℓ) (f (h j, (sigma (h j)).symm (segProd h (j + 1) ℓ))))
          (sigma (segProd h 0 ℓ) m) -
      ∑ j ∈ Finset.range (ℓ - 1),
        yl (bd (segProd h j ℓ) (β (h j, (sigma (h j)).symm (segProd h (j + 1) ℓ))))
          (sigma (segProd h 0 ℓ) m) := by
  induction ℓ generalizing h m with
  | zero => rw [segProd_of_le h le_rfl, LeftBrace.one_eq_zero, hf0 m]; simp
  | succ ℓ ih =>
    rcases eq_or_ne ℓ 0 with rfl | hℓ0
    · simp only [zero_add, Finset.range_one, Finset.sum_singleton, tsub_self, Finset.range_zero,
        Finset.sum_empty, add_zero, sub_zero]
      rw [segProd_succ_right h le_rfl, segProd_of_le h le_rfl, segProd_of_le h le_rfl, one_mul,
        LeftBrace.one_eq_zero, hAct.bd_zero_left, sigma_zero_left]
    · have h1ℓ : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
      have hseg0 : segProd h 0 (ℓ + 1) = h 0 * segProd h 1 (ℓ + 1) :=
        segProd_succ_left h (by omega)
      have hstep := isHorizontalCocycleCond_iff_mul.mp hf (h 0) (segProd h 1 (ℓ + 1)) m
      have hsig_all :
          sigma (segProd h 1 (ℓ + 1)) (sigma (h 0) m) = sigma (segProd h 0 (ℓ + 1)) m := by
        rw [← sigma_mul, ← hseg0]
      have hsig_pref : ∀ j : ℕ,
          sigma (segProd h 1 (j + 1)) (sigma (h 0) m) = sigma (segProd h 0 (j + 1)) m :=
        fun j ↦ by rw [← sigma_mul, ← segProd_succ_left h (by omega)]
      have ih' := ih (fun t ↦ h (t + 1)) (sigma (h 0) m)
      simp only [segProd_shift, hsig_all] at ih'
      rw [← hseg0] at hstep; rw [hstep, ih']
      have hs1 : ∑ j ∈ Finset.range (ℓ + 1),
            bd (segProd h (j + 1) (ℓ + 1)) (f (h j, sigma (segProd h 0 j) m)) =
          (∑ j ∈ Finset.range ℓ, bd (segProd h (j + 2) (ℓ + 1))
              (f (h (j + 1), sigma (segProd h 1 (j + 1)) (sigma (h 0) m)))) +
            bd (segProd h 1 (ℓ + 1)) (f (h 0, m)) := by
        rw [Finset.sum_range_succ', segProd_of_le h le_rfl, LeftBrace.one_eq_zero, sigma_zero_left]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hsig_pref j]
      have hs2 := sum_range_eq_add_zero h1ℓ fun j ↦
        yl (bd (segProd h (j + 1) (ℓ + 1))
            (f (h j, (sigma (h j)).symm (segProd h (j + 1) (ℓ + 1)))))
          (sigma (segProd h 0 (ℓ + 1)) m)
      have hs3 := sum_range_eq_add_zero h1ℓ fun j ↦
        yl (bd (segProd h j (ℓ + 1))
            (β (h j, (sigma (h j)).symm (segProd h (j + 1) (ℓ + 1)))))
          (sigma (segProd h 0 (ℓ + 1)) m)
      rw [Nat.add_sub_cancel, hs1, hs2, hs3]
      simp only [zero_add, show ∀ j, j + 1 + 1 = j + 2 by intro j; omega]; abel

private lemma prod_list_ofFn_eq_finset_prod {M : Type*} [CommMonoid M] :
    ∀ {s : ℕ} (g : Fin s → M), (List.ofFn g).prod = ∏ j : Fin s, g j
  | 0, g => by simp
  | s + 1, g => by
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, prod_list_ofFn_eq_finset_prod]

private lemma segProd_mulFactor_eq {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (hr : ∀ j, 1 ≤ r j) (h : H) :
    segProd (mulFactor eMul h) 0 s = h := by
  let x := eMul.symm h
  have hx : x = ∏ j : Fin s, Pi.mulSingle j (Multiplicative.ofAdd (1 : ZMod (r j))) ^
      ((x j).toAdd).val := by
    ext k; rw [Finset.prod_apply]
    have hterm : ∀ j : Fin s,
        (Pi.mulSingle (M := fun i ↦ Multiplicative (ZMod (r i))) j
          (Multiplicative.ofAdd (1 : ZMod (r j))) ^ ((x j).toAdd).val) k =
          if j = k then x k else 1 := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; have : NeZero (r j) := ⟨by have := hr j; omega⟩
        simp [← ofAdd_nsmul]
      · simp [hjk]
    simp [hterm]
  have heq : h = (List.ofFn (fun j : Fin s ↦
      mulBasis eMul j ^ ((x j).toAdd).val)).prod := by
    rw [← prod_list_ofFn_eq_finset_prod] at hx
    conv_lhs => rw [← eMul.apply_symm_apply h, show eMul.symm h = x from rfl, hx]
    rw [map_list_prod eMul, List.map_ofFn]
    congr 1; ext j; simp [mulBasis_apply]
  have hlist : (List.range s).map (fun t ↦ mulFactor eMul h (0 + t)) =
      List.ofFn (fun j : Fin s ↦ mulBasis eMul j ^ ((x j).toAdd).val) := by
    refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
    have his : i < s := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range, zero_add, List.getElem_ofFn,
      mulFactor_apply_lt eMul h his]; rfl
  rw [segProd_def, Nat.sub_zero, hlist, heq.symm]

/-- Explicit $\mathbb{Z}$-linear evaluation map sending
$(\gamma, (j, i) \mapsto f(a_j, e_i))$ to $f(h, l)$ for any total $2$-cocycle $(\alpha_\gamma,
-f)$ when $(H, \times) \simeq_* \prod_{j : \mathrm{Fin}\,s} \mathbb{Z}/r_j\mathbb{Z}$. -/
def ppal1Eval (hAct : LeftBrace.IsExtensionAction H I bd yl) {n s : ℕ} {d : Fin n → ℕ}
    {r : Fin s → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (h l : H) :
    (Fin n → I) × (Fin s → Fin n → I) →+ I :=
  AddMonoidHom.mk' (fun p ↦
    (∑ j : Fin s, bd (segProd (mulFactor eMul h) (j.1 + 1) s)
      (powQuasiLinearEval hAct eAdd hd (mulBasis eMul j) ((eMul.symm h j).toAdd).val
        (sigma (segProd (mulFactor eMul h) 0 j.1) l) (p.1, p.2 j))) +
    (∑ j : Fin (s - 1), yl (bd (segProd (mulFactor eMul h) (j.1 + 1) s)
        (powQuasiLinearEval hAct eAdd hd (mulBasis eMul ⟨j.1, by omega⟩)
          ((eMul.symm h ⟨j.1, by omega⟩).toAdd).val
          ((sigma (mulFactor eMul h j.1)).symm (segProd (mulFactor eMul h) (j.1 + 1) s))
          (p.1, p.2 ⟨j.1, by omega⟩)))
      (sigma (segProd (mulFactor eMul h) 0 s) l)) -
    (∑ j : Fin (s - 1), yl (bd (segProd (mulFactor eMul h) j.1 s)
        ((stdSymmCocycleOn eAdd hd p.1).1.1 (mulFactor eMul h j.1,
          (sigma (mulFactor eMul h j.1)).symm (segProd (mulFactor eMul h) (j.1 + 1) s))))
      (sigma (segProd (mulFactor eMul h) 0 s) l))) fun p q ↦ by
    have h1 : ∀ j : Fin s,
        powQuasiLinearEval hAct eAdd hd (mulBasis eMul j) ((eMul.symm h j).toAdd).val
            (sigma (segProd (mulFactor eMul h) 0 j.1) l) ((p + q).1, (p + q).2 j) =
          powQuasiLinearEval hAct eAdd hd (mulBasis eMul j) ((eMul.symm h j).toAdd).val
              (sigma (segProd (mulFactor eMul h) 0 j.1) l) (p.1, p.2 j) +
            powQuasiLinearEval hAct eAdd hd (mulBasis eMul j) ((eMul.symm h j).toAdd).val
              (sigma (segProd (mulFactor eMul h) 0 j.1) l) (q.1, q.2 j) := fun j ↦
      map_add (powQuasiLinearEval hAct eAdd hd (mulBasis eMul j) ((eMul.symm h j).toAdd).val
        (sigma (segProd (mulFactor eMul h) 0 j.1) l)) (p.1, p.2 j) (q.1, q.2 j)
    have h2 : ∀ j : Fin (s - 1),
        powQuasiLinearEval hAct eAdd hd (mulBasis eMul ⟨j.1, by omega⟩)
            ((eMul.symm h ⟨j.1, by omega⟩).toAdd).val
            ((sigma (mulFactor eMul h j.1)).symm (segProd (mulFactor eMul h) (j.1 + 1) s))
            ((p + q).1, (p + q).2 ⟨j.1, by omega⟩) =
          powQuasiLinearEval hAct eAdd hd (mulBasis eMul ⟨j.1, by omega⟩)
              ((eMul.symm h ⟨j.1, by omega⟩).toAdd).val
              ((sigma (mulFactor eMul h j.1)).symm (segProd (mulFactor eMul h) (j.1 + 1) s))
              (p.1, p.2 ⟨j.1, by omega⟩) +
            powQuasiLinearEval hAct eAdd hd (mulBasis eMul ⟨j.1, by omega⟩)
              ((eMul.symm h ⟨j.1, by omega⟩).toAdd).val
              ((sigma (mulFactor eMul h j.1)).symm (segProd (mulFactor eMul h) (j.1 + 1) s))
              (q.1, q.2 ⟨j.1, by omega⟩) := fun j ↦
      map_add (powQuasiLinearEval hAct eAdd hd (mulBasis eMul ⟨j.1, by omega⟩)
          ((eMul.symm h ⟨j.1, by omega⟩).toAdd).val
          ((sigma (mulFactor eMul h j.1)).symm (segProd (mulFactor eMul h) (j.1 + 1) s)))
        (p.1, p.2 ⟨j.1, by omega⟩) (q.1, q.2 ⟨j.1, by omega⟩)
    simp_rw [h1, h2]
    simp only [Prod.fst_add, map_add, AddSubgroup.coe_add, Pi.add_apply, hAct.bd_add,
      hAct.yl_add_left, Finset.sum_add_distrib]; abel
@[simp, grind =]
theorem ppal1Eval_apply (hAct : LeftBrace.IsExtensionAction H I bd yl) {n s : ℕ} {d : Fin n → ℕ}
    {r : Fin s → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (h l : H)
    (p : (Fin n → I) × (Fin s → Fin n → I)) :
    ppal1Eval hAct eAdd hd eMul h l p =
      (∑ j : Fin s, bd (segProd (mulFactor eMul h) (j.1 + 1) s)
        (powQuasiLinearEval hAct eAdd hd (mulBasis eMul j) ((eMul.symm h j).toAdd).val
          (sigma (segProd (mulFactor eMul h) 0 j.1) l) (p.1, p.2 j))) +
      (∑ j : Fin (s - 1), yl (bd (segProd (mulFactor eMul h) (j.1 + 1) s)
          (powQuasiLinearEval hAct eAdd hd (mulBasis eMul ⟨j.1, by omega⟩)
            ((eMul.symm h ⟨j.1, by omega⟩).toAdd).val
            ((sigma (mulFactor eMul h j.1)).symm (segProd (mulFactor eMul h) (j.1 + 1) s))
            (p.1, p.2 ⟨j.1, by omega⟩)))
        (sigma (segProd (mulFactor eMul h) 0 s) l)) -
      (∑ j : Fin (s - 1), yl (bd (segProd (mulFactor eMul h) j.1 s)
          ((stdSymmCocycleOn eAdd hd p.1).1.1 (mulFactor eMul h j.1,
            (sigma (mulFactor eMul h j.1)).symm (segProd (mulFactor eMul h) (j.1 + 1) s))))
        (sigma (segProd (mulFactor eMul h) 0 s) l)) := rfl
/-- Definitional equality for `ppal1Eval`. -/
theorem ppal1Eval_def (hAct : LeftBrace.IsExtensionAction H I bd yl) {n s : ℕ} {d : Fin n → ℕ}
    {r : Fin s → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (h l : H) :
    (ppal1Eval hAct eAdd hd eMul h l : (Fin n → I) × (Fin s → Fin n → I) → I) =
      fun p ↦ ppal1Eval hAct eAdd hd eMul h l p := rfl
/-- Theorem `\label{ppal1}` (linear determination): for any total $2$-cocycle
$(\alpha_\gamma, -f)$, $f(h, l)$ equals `ppal1Eval` evaluated on
$(\gamma, (j, i) \mapsto f(a_j, e_i))$. -/
theorem mem_twoCocycles_eq_ppal1Eval {hAct : LeftBrace.IsExtensionAction H I bd yl}
    {n s : ℕ} {d : Fin n → ℕ} {r : Fin s → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (hr : ∀ j, 1 ≤ r j) {γ : Fin n → I} {f : AddGroup.pointedTwoCochains H I}
    (hcoc : ((stdSymmCocycleOn eAdd hd γ).1, -f) ∈ twoCocycles hAct) (h l : H) :
    f.1 (h, l) =
      ppal1Eval hAct eAdd hd eMul h l (γ, fun j i ↦ f.1 (mulBasis eMul j, addBasis eAdd i)) := by
  obtain ⟨_, hhor⟩ := (stdSymmCocycleOn_pair_neg_mem_twoCocycles_iff hAct eAdd hd γ f).mp hcoc
  have hf0 : ∀ y : H, f.1 (0, y) = 0 := fun y ↦ (AddGroup.mem_pointedTwoCochains_iff.mp f.2 y).1
  have hseg := horizontalCocycleCond_segProd hAct hhor hf0 (mulFactor eMul h) s l
  rw [segProd_mulFactor_eq eMul hr h] at hseg
  rw [hseg, ppal1Eval_apply, segProd_mulFactor_eq eMul hr h,
    ← Fin.sum_univ_eq_sum_range _ s, ← Fin.sum_univ_eq_sum_range _ (s - 1),
    ← Fin.sum_univ_eq_sum_range (fun j ↦ yl (bd (segProd (mulFactor eMul h) j s)
      ((stdSymmCocycleOn eAdd hd γ).1.1 (mulFactor eMul h j,
        (sigma (mulFactor eMul h j)).symm (segProd (mulFactor eMul h) (j + 1) s))))
      (sigma h l)) (s - 1)]
  have hpow : ∀ (j : Fin s) (y : H), f.1 (mulFactor eMul h j.1, y) =
      powQuasiLinearEval hAct eAdd hd (mulBasis eMul j) ((eMul.symm h j).toAdd).val y
        (γ, fun i ↦ f.1 (mulBasis eMul j, addBasis eAdd i)) := fun j y ↦ by
    rw [mulFactor_apply_lt eMul h j.isLt]; exact mem_twoCocycles_pow_left_eq eAdd hd hcoc _ _ _
  have ht1 : ∀ j : Fin s,
      bd (segProd (mulFactor eMul h) (j.1 + 1) s)
        (f.1 (mulFactor eMul h j.1, sigma (segProd (mulFactor eMul h) 0 j.1) l)) =
      bd (segProd (mulFactor eMul h) (j.1 + 1) s)
        (powQuasiLinearEval hAct eAdd hd (mulBasis eMul j) ((eMul.symm h j).toAdd).val
          (sigma (segProd (mulFactor eMul h) 0 j.1) l)
          (γ, fun i ↦ f.1 (mulBasis eMul j, addBasis eAdd i))) := fun j ↦ by rw [hpow j]
  have ht2 : ∀ j : Fin (s - 1),
      yl (bd (segProd (mulFactor eMul h) (j.1 + 1) s) (f.1 (mulFactor eMul h j.1,
          (sigma (mulFactor eMul h j.1)).symm (segProd (mulFactor eMul h) (j.1 + 1) s))))
        (sigma h l) =
      yl (bd (segProd (mulFactor eMul h) (j.1 + 1) s)
          (powQuasiLinearEval hAct eAdd hd (mulBasis eMul ⟨j.1, by omega⟩)
            ((eMul.symm h ⟨j.1, by omega⟩).toAdd).val
            ((sigma (mulFactor eMul h j.1)).symm (segProd (mulFactor eMul h) (j.1 + 1) s))
            (γ, fun i ↦ f.1 (mulBasis eMul ⟨j.1, by omega⟩, addBasis eAdd i))))
        (sigma h l) := fun j ↦ by rw [hpow ⟨j.1, by omega⟩]
  simp_rw [ht1, ht2]

/-- Theorem `\label{ppal1}` (uniqueness): two total $2$-cocycles $(\alpha_\gamma, -f_1)$ and
$(\alpha_\gamma, -f_2)$ agreeing on $(a_j, e_i)$ for all $j, i$ are equal. -/
theorem mem_twoCocycles_eq_of_mulBasis_addBasis {hAct : LeftBrace.IsExtensionAction H I bd yl}
    {n s : ℕ} {d : Fin n → ℕ} {r : Fin s → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (hr : ∀ j, 1 ≤ r j) {γ : Fin n → I} {f₁ f₂ : AddGroup.pointedTwoCochains H I}
    (hcoc₁ : ((stdSymmCocycleOn eAdd hd γ).1, -f₁) ∈ twoCocycles hAct)
    (hcoc₂ : ((stdSymmCocycleOn eAdd hd γ).1, -f₂) ∈ twoCocycles hAct)
    (hagree : ∀ j i, f₁.1 (mulBasis eMul j, addBasis eAdd i) =
      f₂.1 (mulBasis eMul j, addBasis eAdd i)) : f₁ = f₂ := by
  ext ⟨h, l⟩
  rw [mem_twoCocycles_eq_ppal1Eval eAdd hd eMul hr hcoc₁,
    mem_twoCocycles_eq_ppal1Eval eAdd hd eMul hr hcoc₂,
    show (fun j i ↦ f₁.1 (mulBasis eMul j, addBasis eAdd i)) =
      fun j i ↦ f₂.1 (mulBasis eMul j, addBasis eAdd i) from funext fun j ↦ funext (hagree j)]

/-- Theorem `\label{ppal1}` (cyclic-order relation `[2.13]`): evaluating `[2.12]` at
$h = a_j$ and $k = r_j$ yields $0$. -/
theorem mem_twoCocycles_mulBasis_order_eq {hAct : LeftBrace.IsExtensionAction H I bd yl}
    {n s : ℕ} {d : Fin n → ℕ} {r : Fin s → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    {γ : Fin n → I} {f : AddGroup.pointedTwoCochains H I}
    (hcoc : ((stdSymmCocycleOn eAdd hd γ).1, -f) ∈ twoCocycles hAct) (j : Fin s) (m : H) :
    ∑ ℓ ∈ Finset.range (r j),
        bd (mulBasis eMul j ^ (r j - 1 - ℓ))
          (f.1 (mulBasis eMul j, sigma (mulBasis eMul j ^ ℓ) m)) +
      ∑ ℓ ∈ Finset.Ico 1 (r j),
        yl (bd (mulBasis eMul j ^ ℓ)
          (f.1 (mulBasis eMul j, mulShift (mulBasis eMul j) ℓ))) m -
      ∑ ℓ ∈ Finset.Ico 1 (r j),
        yl (bd (mulBasis eMul j ^ (ℓ + 1))
          ((stdSymmCocycleOn eAdd hd γ).1.1 (mulBasis eMul j, mulShift (mulBasis eMul j) ℓ)))
          m = 0 := by
  obtain ⟨_, hhor⟩ := (stdSymmCocycleOn_pair_neg_mem_twoCocycles_iff hAct eAdd hd γ f).mp hcoc
  have hf0 : ∀ y : H, f.1 (0, y) = 0 := fun y ↦ (AddGroup.mem_pointedTwoCochains_iff.mp f.2 y).1
  have hpow := horizontalCocycleCond_pow_left hAct hhor hf0 (r j) (mulBasis eMul j) m
  rw [mulBasis_pow_eq_one, LeftBrace.one_eq_zero, hf0 m, sigma_zero_left] at hpow
  simp_rw [Nat.sub_right_comm (r j) _ 1] at hpow; exact hpow.symm

end CocycleProperties

section Section23AndWitnesses

/-- Formula `[2.25]`: combined expansion of $f(h, \sum_i \lambda_i e_i)$ for
$0 \le \lambda_i < d_i$. -/
theorem isAlphaQuasiLinear_sum_nsmul_addBasis {H I : Type*} [LeftBrace H] [AddCommGroup I]
    {bd : H → I → I} {yl : I → H → I} (hAct : LeftBrace.IsExtensionAction H I bd yl)
    {n : ℕ} {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    {γ : Fin n → I} {f : H × H → I}
    (hf : IsAlphaQuasiLinear bd (stdSymmCocycleOn eAdd hd γ).1.1 f) (h : H)
    {lam : Fin n → ℕ} (hlam : ∀ i : Fin n, lam i < d i) :
    f (h, ∑ i : Fin n, lam i • addBasis eAdd i) =
      ∑ i : Fin n, lam i • f (h, addBasis eAdd i) +
      ∑ i : Fin n, ∑ ℓ ∈ Finset.Ico 1 (lam i),
        (stdSymmCocycleOn eAdd hd γ).1.1
          (sigma h (addBasis eAdd i), ℓ • sigma h (addBasis eAdd i)) +
      ∑ k : Fin n, (stdSymmCocycleOn eAdd hd γ).1.1
        (∑ i ∈ Finset.univ.filter (· < k), lam i • sigma h (addBasis eAdd i),
          lam k • sigma h (addBasis eAdd k)) := by
  rw [isAlphaQuasiLinear_sum_addBasis hAct eAdd hd hf h lam]
  have hterm : ∀ i : Fin n, f (h, lam i • addBasis eAdd i) =
      lam i • f (h, addBasis eAdd i) + ∑ ℓ ∈ Finset.Ico 1 (lam i),
        (stdSymmCocycleOn eAdd hd γ).1.1
          (sigma h (addBasis eAdd i), ℓ • sigma h (addBasis eAdd i)) :=
    fun i ↦ isAlphaQuasiLinear_nsmul_addBasis hAct eAdd hd hf h i (hlam i)
  simp_rw [hterm, Finset.sum_add_distrib]

/-- Literal printed RHS of Proposition `\label{calculo de f 1}` (line 1237, carrying the erroneous
`+` sign before the third sum). -/
def calculoDeF1PaperRaw {H I : Type*} [LeftBrace H] [AddCommGroup I]
    (bd : H → I → I) (yl : I → H → I) (β f : H × H → I) (h : ℕ → H) (ℓ : ℕ) (m : H) : I :=
  ∑ j ∈ Finset.range ℓ, bd (segProd h (j + 1) ℓ) (f (h j, sigma (segProd h 0 j) m)) +
    ∑ j ∈ Finset.range (ℓ - 1),
      yl (bd (segProd h (j + 1) ℓ) (f (h j, (sigma (h j)).symm (segProd h (j + 1) ℓ))))
        (sigma (segProd h 0 ℓ) m) +
    ∑ j ∈ Finset.range (ℓ - 1),
      yl (bd (segProd h j ℓ) (β (h j, (sigma (h j)).symm (segProd h (j + 1) ℓ))))
        (sigma (segProd h 0 ℓ) m)

/-- Definitional equality for `calculoDeF1PaperRaw`. -/
theorem calculoDeF1PaperRaw_def {H I : Type*} [LeftBrace H] [AddCommGroup I]
    (bd : H → I → I) (yl : I → H → I) (β f : H × H → I) (h : ℕ → H) (ℓ : ℕ) :
    calculoDeF1PaperRaw bd yl β f h ℓ = fun m ↦
      ∑ j ∈ Finset.range ℓ, bd (segProd h (j + 1) ℓ) (f (h j, sigma (segProd h 0 j) m)) +
        ∑ j ∈ Finset.range (ℓ - 1),
          yl (bd (segProd h (j + 1) ℓ) (f (h j, (sigma (h j)).symm (segProd h (j + 1) ℓ))))
            (sigma (segProd h 0 ℓ) m) +
        ∑ j ∈ Finset.range (ℓ - 1),
          yl (bd (segProd h j ℓ) (β (h j, (sigma (h j)).symm (segProd h (j + 1) ℓ))))
            (sigma (segProd h 0 ℓ) m) := rfl

@[simp, grind =]
theorem calculoDeF1PaperRaw_apply {H I : Type*} [LeftBrace H] [AddCommGroup I]
    (bd : H → I → I) (yl : I → H → I) (β f : H × H → I) (h : ℕ → H) (ℓ : ℕ) (m : H) :
    calculoDeF1PaperRaw bd yl β f h ℓ m =
      ∑ j ∈ Finset.range ℓ, bd (segProd h (j + 1) ℓ) (f (h j, sigma (segProd h 0 j) m)) +
        ∑ j ∈ Finset.range (ℓ - 1),
          yl (bd (segProd h (j + 1) ℓ) (f (h j, (sigma (h j)).symm (segProd h (j + 1) ℓ))))
            (sigma (segProd h 0 ℓ) m) +
        ∑ j ∈ Finset.range (ℓ - 1),
          yl (bd (segProd h j ℓ) (β (h j, (sigma (h j)).symm (segProd h (j + 1) ℓ))))
            (sigma (segProd h 0 ℓ) m) := rfl

private lemma three_mul_zmod3_val_add (a b : ZMod 3) :
    (3 : ZMod 9) * ((a + b).val : ZMod 9) = 3 * (a.val : ZMod 9) + 3 * (b.val : ZMod 9) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma segProd_const_trivial {G : Type*} [AddCommGroup G] (x : G) (a b : ℕ) :
    segProd (fun _ ↦ TrivialLeftBrace.ofAdd x) a b = TrivialLeftBrace.ofAdd ((b - a) • x) := by
  rw [segProd_def]; generalize b - a = k
  induction k with
  | zero => simp [TrivialLeftBrace.ext_iff]
  | succ k ih => rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ih, succ_nsmul]; rfl

private lemma erratum2_witness_setup :
    let H := TrivialLeftBrace (ZMod 3)
    let I := ZMod 9 × ZMod 9
    let bd : H → I → I := fun h v ↦ (v.1 + 3 * (h.toAdd.val : ZMod 9) * v.2, v.2)
    let yl : I → H → I := fun v h ↦ (3 * (h.toAdd.val : ZMod 9) * v.2, 0)
    ∃ (hAct : LeftBrace.IsExtensionAction H I bd yl)
      (eAdd : (Fin 1 → ZMod 3) ≃+ H) (hd : ∀ i : Fin 1, 2 ≤ (fun _ ↦ 3) i)
      (γ : Fin 1 → I) (f : AddGroup.pointedTwoCochains H I),
      ((stdSymmCocycleOn eAdd hd γ).1, -f) ∈ twoCocycles hAct ∧
        IsAlphaQuasiLinear bd (stdSymmCocycleOn eAdd hd γ).1.1 f.1 ∧
        IsHorizontalCocycleCond bd yl (stdSymmCocycleOn eAdd hd γ).1.1 f.1 ∧
        (stdSymmCocycleOn eAdd hd γ).1.1 ≠ 0 ∧ f.1 ≠ 0 ∧ yl ≠ 0 ∧
        (let h : ℕ → H := fun _ ↦ TrivialLeftBrace.ofAdd 1
         let m : H := TrivialLeftBrace.ofAdd 1
         f.1 (segProd h 0 3, m) = (0, 0) ∧
           calculoDeF1PaperRaw bd yl (stdSymmCocycleOn eAdd hd γ).1.1 f.1 h 3 m = (6, 0) ∧
           f.1 (segProd h 0 3, m) ≠
             calculoDeF1PaperRaw bd yl (stdSymmCocycleOn eAdd hd γ).1.1 f.1 h 3 m) := by
  intro H I bd yl
  have htriv : ∀ a b : H, sigma a b = b :=
    (LeftBrace.isTrivial_iff_forall_sigma_eq H).mp TrivialLeftBrace.isTrivial
  have hAct : LeftBrace.IsExtensionAction H I bd yl := by
    rw [LeftBrace.isExtensionAction_iff]
    refine ⟨fun u v h ↦ Prod.ext (by
        change 3 * (h.toAdd.val : ZMod 9) * (u.2 + v.2) =
          3 * (h.toAdd.val : ZMod 9) * u.2 + 3 * (h.toAdd.val : ZMod 9) * v.2
        ring) rfl,
      fun u h l ↦ Prod.ext (by
        change (3 : ZMod 9) * ((h.toAdd + l.toAdd).val : ZMod 9) * u.2 =
          3 * (h.toAdd.val : ZMod 9) * u.2 + 3 * (l.toAdd.val : ZMod 9) * u.2
        rw [three_mul_zmod3_val_add]; ring) rfl,
      ⟨fun l h v ↦ Prod.ext (by
        change v.1 + 3 * ((l.toAdd + h.toAdd).val : ZMod 9) * v.2 =
          (v.1 + 3 * (l.toAdd.val : ZMod 9) * v.2) + 3 * (h.toAdd.val : ZMod 9) *
            (v.1 + 3 * (l.toAdd.val : ZMod 9) * v.2, v.2).2
        rw [three_mul_zmod3_val_add]; ring) rfl,
       fun h u v ↦ Prod.ext (by
         change (u.1 + v.1) + 3 * (h.toAdd.val : ZMod 9) * (u.2 + v.2) =
           (u.1 + 3 * (h.toAdd.val : ZMod 9) * u.2) + (v.1 + 3 * (h.toAdd.val : ZMod 9) * v.2)
         ring) rfl,
       fun v ↦ Prod.ext (by simp [bd]) rfl⟩,
      fun h l v ↦ Prod.ext (by
        rw [htriv]
        change 3 * (l.toAdd.val : ZMod 9) * (v.1 + 3 * (h.toAdd.val : ZMod 9) * v.2, v.2).2 =
          (3 * (l.toAdd.val : ZMod 9) * v.2 + 3 * (h.toAdd.val : ZMod 9) * 0) +
            3 * (l.toAdd.val : ZMod 9) * (3 * (h.toAdd.val : ZMod 9) * v.2, 0).2
        ring) (by rw [htriv]; rfl)⟩
  let eAdd : (Fin 1 → ZMod 3) ≃+ H :=
    { toFun := fun x ↦ TrivialLeftBrace.ofAdd (x 0), invFun := fun h _ ↦ h.toAdd,
      left_inv := fun x ↦ funext fun i ↦ by fin_cases i; rfl,
      right_inv := fun _ ↦ TrivialLeftBrace.ext rfl, map_add' := fun _ _ ↦ rfl }
  have hd : ∀ _ : Fin 1, 2 ≤ 3 := fun _ ↦ by decide
  let γ : Fin 1 → I := fun _ ↦ (0, 1)
  let f : AddGroup.pointedTwoCochains H I :=
    ⟨fun p ↦ (((p.1.toAdd.val * p.2.toAdd.val : ℕ) : ZMod 9), 0),
      AddGroup.mem_pointedTwoCochains_iff.mpr fun _ ↦ ⟨by simp; rfl, by simp; rfl⟩⟩
  have hαval : ∀ a b : H, (stdSymmCocycleOn eAdd hd γ).1.1 (a, b) =
      if 3 ≤ a.toAdd.val + b.toAdd.val then (0, 1) else (0, 0) := fun a b ↦ by
    rw [stdSymmCocycleOn_apply]; simp [eAdd, γ]; rfl
  have haql : IsAlphaQuasiLinear bd (stdSymmCocycleOn eAdd hd γ).1.1 f.1 := by
    rintro ⟨h⟩ ⟨l⟩ ⟨m⟩; simp only [htriv, hαval]
    change (((h.val * (l + m).val : ℕ) : ZMod 9), (0 : ZMod 9)) =
      (((h.val * l.val : ℕ) : ZMod 9), 0) + (((h.val * m.val : ℕ) : ZMod 9), 0) +
        (if 3 ≤ l.val + m.val then (0, 1) else (0, 0)) -
        bd (TrivialLeftBrace.ofAdd h) (if 3 ≤ l.val + m.val then (0, 1) else (0, 0))
    fin_cases h <;> fin_cases l <;> fin_cases m <;> decide
  have hhor : IsHorizontalCocycleCond bd yl (stdSymmCocycleOn eAdd hd γ).1.1 f.1 := by
    rintro ⟨h⟩ ⟨l⟩ ⟨m⟩; simp only [htriv, hαval]
    change ((((h + l).val * m.val : ℕ) : ZMod 9), (0 : ZMod 9)) =
      (((l.val * m.val : ℕ) : ZMod 9), 0) +
        bd (TrivialLeftBrace.ofAdd l) (((h.val * m.val : ℕ) : ZMod 9), 0) +
        yl (bd (TrivialLeftBrace.ofAdd l) (((h.val * l.val : ℕ) : ZMod 9), 0))
          (TrivialLeftBrace.ofAdd m) -
        yl (bd (TrivialLeftBrace.ofAdd (h + l)) (if 3 ≤ h.val + l.val then (0, 1) else (0, 0)))
          (TrivialLeftBrace.ofAdd m)
    fin_cases h <;> fin_cases l <;> fin_cases m <;> decide
  have hcoc : ((stdSymmCocycleOn eAdd hd γ).1, -f) ∈ twoCocycles hAct :=
    (stdSymmCocycleOn_pair_neg_mem_twoCocycles_iff hAct eAdd hd γ f).mpr ⟨haql, hhor⟩
  have hαne : (stdSymmCocycleOn eAdd hd γ).1.1 ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 (TrivialLeftBrace.ofAdd 1, TrivialLeftBrace.ofAdd 2)
    rw [hαval] at h1; revert h1; decide
  have hfne : f.1 ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 (TrivialLeftBrace.ofAdd 1, TrivialLeftBrace.ofAdd 1); revert h1; decide
  have hylne : yl ≠ 0 := fun h0 ↦ by
    have h1 := congrFun (congrFun h0 (0, 1)) (TrivialLeftBrace.ofAdd 1); revert h1; decide
  let h : ℕ → H := fun _ ↦ TrivialLeftBrace.ofAdd 1
  let m : H := TrivialLeftBrace.ofAdd 1
  have hsig_symm : ∀ a b : H, (sigma a).symm b = b := fun a b ↦
    (sigma a).injective (by rw [Equiv.apply_symm_apply, htriv])
  have hlhs : f.1 (segProd h 0 3, m) = (0, 0) := by
    rw [segProd_const_trivial]
    change (((((3 • (1 : ZMod 3))).val * (1 : ZMod 3).val : ℕ) : ZMod 9), (0 : ZMod 9)) = (0, 0)
    decide
  have hraw : calculoDeF1PaperRaw bd yl (stdSymmCocycleOn eAdd hd γ).1.1 f.1 h 3 m = (6, 0) := by
    rw [calculoDeF1PaperRaw_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, htriv,
      hsig_symm, hαval]
    change bd (segProd h 3 3) (f.1 (h 2, m)) +
        (bd (segProd h 2 3) (f.1 (h 1, m)) + bd (segProd h 1 3) (f.1 (h 0, m))) +
        (yl (bd (segProd h 2 3) (f.1 (h 1, segProd h 2 3))) m +
          yl (bd (segProd h 1 3) (f.1 (h 0, segProd h 1 3))) m) +
        (yl (bd (segProd h 1 3) (if 3 ≤ (h 1).toAdd.val + (segProd h 2 3).toAdd.val
            then (0, 1) else (0, 0))) m +
          yl (bd (segProd h 0 3) (if 3 ≤ (h 0).toAdd.val + (segProd h 1 3).toAdd.val
            then (0, 1) else (0, 0))) m) = (6, 0)
    rw [segProd_const_trivial, segProd_const_trivial, segProd_const_trivial, segProd_const_trivial]
    decide
  exact ⟨hAct, eAdd, hd, γ, f, hcoc, haql, hhor, hαne, hfne, hylne, hlhs, hraw,
    by rw [hlhs, hraw]; decide⟩

/-- Erratum 2 witness refuting the literal printed `+` sign in `calculoDeF1PaperRaw` on
$H = \mathrm{TrivialLeftBrace}(\mathbb{Z}/3\mathbb{Z})$ and
$I = \mathbb{Z}/9\mathbb{Z} \times \mathbb{Z}/9\mathbb{Z}$ at $\ell = 3$, $h = (1, 1, 1)$,
$m = 1$ (where LHS $= (0, 0)$ while `calculoDeF1PaperRaw` $= (6, 0)$). -/
theorem exists_counterexample_calculoDeF1PaperRaw_ne :
    ∃ (bd : TrivialLeftBrace (ZMod 3) → ZMod 9 × ZMod 9 → ZMod 9 × ZMod 9)
      (yl : ZMod 9 × ZMod 9 → TrivialLeftBrace (ZMod 3) → ZMod 9 × ZMod 9)
      (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod 3)) (ZMod 9 × ZMod 9) bd yl)
      (β : AddGroup.pointedSymmTwoCochains (TrivialLeftBrace (ZMod 3)) (ZMod 9 × ZMod 9))
      (f : AddGroup.pointedTwoCochains (TrivialLeftBrace (ZMod 3)) (ZMod 9 × ZMod 9))
      (h : ℕ → TrivialLeftBrace (ZMod 3)) (ℓ : ℕ) (m : TrivialLeftBrace (ZMod 3)),
      (β, -f) ∈ twoCocycles hAct ∧
        f.1 (segProd h 0 ℓ, m) = (0, 0) ∧
        calculoDeF1PaperRaw bd yl β.1 f.1 h ℓ m = (6, 0) ∧
        f.1 (segProd h 0 ℓ, m) ≠ calculoDeF1PaperRaw bd yl β.1 f.1 h ℓ m := by
  obtain ⟨hAct, eAdd, hd, γ, f, hcoc, _, _, _, _, _, hlhs, hraw, hne⟩ := erratum2_witness_setup
  exact ⟨_, _, hAct, (stdSymmCocycleOn eAdd hd γ).1, f,
    fun _ ↦ TrivialLeftBrace.ofAdd 1, 3, TrivialLeftBrace.ofAdd 1, hcoc, hlhs, hraw, hne⟩

/-- Positive non-vacuity witness for `IsAlphaQuasiLinear` on nontrivial carriers with
$\alpha \ne 0$ and $f \ne 0$. -/
theorem exists_nontrivial_isAlphaQuasiLinear :
    ∃ (H I : Type) (instH : LeftBrace H) (instI : AddCommGroup I)
      (bd : H → I → I) (α f : H × H → I),
      Nontrivial H ∧ Nontrivial I ∧
        @IsAlphaQuasiLinear H I instH.toAdd (@LeftBrace.instCycleSet H instH) instI bd α f ∧
        α ≠ 0 ∧ f ≠ 0 := by
  obtain ⟨_, eAdd, hd, γ, f, _, haql, _, hαne, hfne, _, _, _, _⟩ := erratum2_witness_setup
  exact ⟨TrivialLeftBrace (ZMod 3), ZMod 9 × ZMod 9, inferInstance, inferInstance, _, _, f.1,
    TrivialLeftBrace.instNontrivial, ⟨⟨(0, 0), (1, 0), by decide⟩⟩, haql, hαne, hfne⟩

/-- Negative witness for `IsAlphaQuasiLinear` on nontrivial carriers. -/
theorem exists_nontrivial_not_isAlphaQuasiLinear :
    ∃ (H I : Type) (instH : LeftBrace H) (instI : AddCommGroup I)
      (bd : H → I → I) (α f : H × H → I),
      Nontrivial H ∧ Nontrivial I ∧
        ¬ @IsAlphaQuasiLinear H I instH.toAdd (@LeftBrace.instCycleSet H instH) instI bd α f := by
  refine ⟨TrivialLeftBrace (ZMod 2), ZMod 2, inferInstance, inferInstance,
    fun _ y ↦ y, 0, fun _ ↦ 1, TrivialLeftBrace.instNontrivial, ⟨⟨0, 1, by decide⟩⟩,
    fun h ↦ ?_⟩
  have h0 := h 0 0 0; revert h0; decide

/-- Positive non-vacuity witness for `IsHorizontalCocycleCond` on nontrivial carriers with
$\Yleft \ne 0$, $\alpha \ne 0$, and $f \ne 0$. -/
theorem exists_nontrivial_isHorizontalCocycleCond :
    ∃ (H I : Type) (instH : LeftBrace H) (instI : AddCommGroup I)
      (bd : H → I → I) (yl : I → H → I) (α f : H × H → I),
      Nontrivial H ∧ Nontrivial I ∧
        @IsHorizontalCocycleCond H I instH.toAdd (@LeftBrace.instCycleSet H instH) instI
          bd yl α f ∧
        yl ≠ 0 ∧ α ≠ 0 ∧ f ≠ 0 := by
  obtain ⟨_, eAdd, hd, γ, f, _, _, hhor, hαne, hfne, hylne, _, _, _⟩ := erratum2_witness_setup
  exact ⟨TrivialLeftBrace (ZMod 3), ZMod 9 × ZMod 9, inferInstance, inferInstance, _, _, _, f.1,
    TrivialLeftBrace.instNontrivial, ⟨⟨(0, 0), (1, 0), by decide⟩⟩, hhor, hylne, hαne, hfne⟩

/-- Negative witness for `IsHorizontalCocycleCond` on nontrivial carriers. -/
theorem exists_nontrivial_not_isHorizontalCocycleCond :
    ∃ (H I : Type) (instH : LeftBrace H) (instI : AddCommGroup I)
      (bd : H → I → I) (yl : I → H → I) (α f : H × H → I),
      Nontrivial H ∧ Nontrivial I ∧
        ¬ @IsHorizontalCocycleCond H I instH.toAdd (@LeftBrace.instCycleSet H instH) instI
          bd yl α f := by
  refine ⟨TrivialLeftBrace (ZMod 2), ZMod 2, inferInstance, inferInstance,
    fun _ y ↦ y, 0, 0, fun _ ↦ 1, TrivialLeftBrace.instNontrivial, ⟨⟨0, 1, by decide⟩⟩,
    fun h ↦ ?_⟩
  have h0 := h 0 0 0; revert h0; decide

end Section23AndWitnesses

end Papers.arxiv_2506_12341
