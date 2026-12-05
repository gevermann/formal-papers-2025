module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghai Huo, Guangbin Ren, Irene Sabadini,
   "Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition",
   arXiv:2512.04707 (v1), https://arxiv.org/abs/2512.04707. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04707.ParaLinear

/-!
# Regular Composition of Octonionic Para-Linear Maps

This module formalizes Section 3 and the algebraic triple-associator identity (5.8)–(5.9) of
Section 5.2 of Qinghai Huo, Guangbin Ren, and Irene Sabadini, *Octonionic Para-linear Self-Adjoint
Operators and Spectral Decomposition* (`arXiv:2512.04707v1`).

## Main declarations

- `Papers.«arxiv-2512.04707».leftMulParaMap`: the left octonionic multiplication operator
  `L_p : x ↦ p ▹ x` bundled as a right para-linear map on an `𝕆`-bimodule.
- `Papers.«arxiv-2512.04707».not_isRightParaLinear_comp_leftMulParaMap`: explicit witness showing
  that the ordinary composition `L_{e_1} ∘ L_{e_2}` of two right para-linear operators on `𝕆` is
  not right para-linear.
- `Papers.«arxiv-2512.04707».regCompLinear`, `regComp`, `regCompPara`: Definition 3.1 regular
  composition `f ⊚ g` characterized uniquely by `Re((f ⊚ g)(x)) = Re(f(g(x)))`.
- `Papers.«arxiv-2512.04707».compAssoc`, `compAssoc_eq_sum`: Definition 3.2 composition associator
  `[f, g, x]_⊚ := (f ⊚ g)(x) - f(g(x))` and Lemma 3.3 basis expansion
  `[f, g, x]_⊚ = ∑_{i=0}^7 e_i ▹ Re(f(B_{e_i}(g, x)))`.
- `Papers.«arxiv-2512.04707».compAssoc_eq_zero_of_isRightOctLinear_right`,
  `compAssoc_eq_zero_of_mem_reSubmodule`, `compAssoc_eq_zero_of_isRightOctLinear_left`: Lemma 3.5
  sufficient conditions for vanishing of the composition associator.
- `Papers.«arxiv-2512.04707».compAssoc_leftMulParaMap_left`, `regComp_leftMulParaMap_left`,
  `compAssoc_leftMulParaMap_right`, `regComp_leftMulParaMap_right`: Lemma 3.6 identities relating
  regular composition with `L_p` and the `𝕆`-bimodule actions on `RightParaLinearMap`.
- `Papers.«arxiv-2512.04707».regCompTripleAssoc`, `reProj_regComp_assoc_eq_zero`: Equations
  (5.8)–(5.9) showing `Re [f, g, h] = 0` for the operator associator of regular composition.

## Source correspondence

- Section 3 (`251103Oselfadjoint.tex:552-676`, `\label{sec:regular_composition}`): introductory
  non-associative obstruction, Definition 3.1 (`\label{def:regular_composition}`), Definition 3.2
  (`\label{def:associator}`), Lemma 3.3 (`\label{lem:associator_formula}`), Lemma 3.5
  (`\label{thm:vanishing_associator}`), and Lemma 3.6 (`\label{lem:Rp prop 2}`).
- Section 5.2 (`251103Oselfadjoint.tex:947-954`, `\label{eq:re [fgh]=0}`): triple regular
  composition associator `[f, g, h]` and vanishing of its operator real part.

## Source discrepancies (`arXiv:2512.04707v1`)

- In Lemma 3.3 (`251103Oselfadjoint.tex:603`), the hypothesis writes `f ∈ Hom_ℝ(M', M')`, whereas
  both Definition 3.1 of `f ⊚ g` and step `f(g(x)) = ∑_{i=0}^7 e_i Re(f(g(x) \overline{e_i}))`
  (`251103Oselfadjoint.tex:618`) require `f` to be right para-linear (`RightParaLinearMap M' M''`).
  This necessity is proved in `compAssoc_formula_counterexample_non_paraLinear`.
- In Lemma 3.6, Eq. (3.5) (`251103Oselfadjoint.tex:673`), `f ⊚ L_p = p ⊙ f` is a typographical
  error for `f ⊚ L_p = f ⊙ p` (as used by the authors themselves in the proof of Theorem 5.6,
  `251103Oselfadjoint.tex:976,988`). We prove `regComp_leftMulParaMap_right` (`f ⊚ L_p = f ◃ p`)
  and refute `f ⊚ L_p = p ▹ f` in `regComp_leftMulParaMap_right_counterexample`.
-/

public section

namespace Papers.arxiv_2512_04707

open TauCeti

/-! ### Left Multiplication Operator and Non-Associative Obstruction -/

section LeftMulAndObstruction

section GeneralBimodule

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [OctBimodule M]

/-- The second right associator of left multiplication `L_p : x ↦ p ▹ x` equals the middle
bimodule associator `midAssoc p x q` (`251103Oselfadjoint.tex:662-666`). -/
theorem secondRightAssoc_octSMulLeft (q p : DivisionOctonionReal) (x : M) :
    secondRightAssoc q (LeftOctModule.octSMulLeft (M := M) p) x = midAssoc p x q := by
  rw [secondRightAssoc_def, midAssoc_def]

/-- Left octonionic scalar multiplication `x ↦ p ▹ x` on any `𝕆`-bimodule is right para-linear
(`251103Oselfadjoint.tex:666`). -/
theorem isRightParaLinear_octSMulLeft (p : DivisionOctonionReal) :
    IsRightParaLinear (LeftOctModule.octSMulLeft (M := M) p) := by
  rw [isRightParaLinear_iff]
  intro q x
  rw [secondRightAssoc_octSMulLeft, reProj_midAssoc]

variable (M) in
/-- Left octonionic multiplication `L_p : M → M` (`x ↦ p ▹ x`) bundled as a right para-linear
operator (`251103Oselfadjoint.tex:662-666`). -/
def leftMulParaMap (p : DivisionOctonionReal) : RightParaLinearMap M M where
  toLinearMap := LeftOctModule.octSMulLeft p
  paraLinear' := isRightParaLinear_octSMulLeft p

@[simp]
theorem leftMulParaMap_toLinearMap (p : DivisionOctonionReal) :
    (leftMulParaMap M p).toLinearMap = LeftOctModule.octSMulLeft p := by rfl

@[simp]
theorem leftMulParaMap_apply (p : DivisionOctonionReal) (x : M) :
    leftMulParaMap M p x = p ▹ x := by rfl

/-- Explicit associator identity `B_q(L_p, x) = [p, x, q]` for `leftMulParaMap`. -/
theorem secondRightAssoc_leftMulParaMap (q p : DivisionOctonionReal) (x : M) :
    secondRightAssoc q (leftMulParaMap M p).toLinearMap x = midAssoc p x q :=
  secondRightAssoc_octSMulLeft q p x

@[simp]
theorem leftMulParaMap_one : leftMulParaMap M 1 = RightParaLinearMap.id M := by
  ext x
  simp

@[simp]
theorem leftMulParaMap_zero : leftMulParaMap M 0 = 0 := by
  ext x
  simp

theorem leftMulParaMap_add (p q : DivisionOctonionReal) :
    leftMulParaMap M (p + q) = leftMulParaMap M p + leftMulParaMap M q := by
  ext x
  simp

theorem leftMulParaMap_smul (r : ℝ) (p : DivisionOctonionReal) :
    leftMulParaMap M (r • p) = r • leftMulParaMap M p := by
  ext x
  simp

/-- Left action `p ⊙ id` on the identity para-linear map equals `L_p`
(`251103Oselfadjoint.tex:987`). -/
theorem octSMulLeft_id_eq_leftMulParaMap (p : DivisionOctonionReal) :
    p ▹ RightParaLinearMap.id M = leftMulParaMap M p := by
  refine RightParaLinearMap.ext_reSubmodule fun u hu ↦ ?_
  rw [RightParaLinearMap.octSMulLeft_apply_of_mem_reSubmodule p _ hu, RightParaLinearMap.id_apply,
    leftMulParaMap_apply]

/-- Right action `id ⊙ p` on the identity para-linear map equals `L_p`
(`251103Oselfadjoint.tex:988`). -/
theorem octSMulRight_id_eq_leftMulParaMap (p : DivisionOctonionReal) :
    RightParaLinearMap.id M ◃ p = leftMulParaMap M p := by
  refine RightParaLinearMap.ext_reSubmodule fun u hu ↦ ?_
  rw [RightParaLinearMap.octSMulRight_apply_of_mem_reSubmodule _ p hu, RightParaLinearMap.id_apply,
    leftMulParaMap_apply, mem_reSubmodule_iff_comm.mp hu p]

end GeneralBimodule

/-- Introductory non-associative obstruction (`251103Oselfadjoint.tex:557-566`): on `Reg 𝕆`,
`L_{e_1}` and `L_{e_2}` are both right para-linear, yet their ordinary composition
`L_{e_1} ∘ L_{e_2}` fails right para-linearity (witnessed at `x = e_4` and `p = e_7`). -/
theorem not_isRightParaLinear_comp_leftMulParaMap :
    ¬ IsRightParaLinear
      ((leftMulParaMap DivisionOctonionReal (octBasis 1)).toLinearMap.comp
        (leftMulParaMap DivisionOctonionReal (octBasis 2)).toLinearMap) := by
  rw [isRightParaLinear_iff]
  intro h
  have h47 := h (octBasis 7) (octBasis 4)
  rcases octBasis_mul_fano with ⟨f123, _, f176, f246, _, f347, _⟩
  have he23 : octBasis 2 * octBasis 3 = octBasis 1 :=
    (octBasis_fano_line_rels (i := 0) (j := 1) (k := 2) f123).2.2.2.2
  have he16 : octBasis 1 * octBasis 6 = -octBasis 7 :=
    (octBasis_fano_line_rels (i := 0) (j := 6) (k := 5) f176).2.1
  have he47 : octBasis 4 * octBasis 7 = octBasis 3 :=
    (octBasis_fano_line_rels (i := 2) (j := 3) (k := 6) f347).2.2.2.2
  have he11 : octBasis 1 * octBasis 1 = -1 := octBasis_succ_sq 0
  have he77 : octBasis 7 * octBasis 7 = -1 := octBasis_succ_sq 6
  rw [secondRightAssoc_def] at h47
  simp only [LinearMap.comp_apply, leftMulParaMap_toLinearMap, octSMulLeft_oct_apply,
    octSMulRight_oct_apply] at h47
  rw [f246, he16, neg_mul, he77, neg_neg, he47, he23, he11, sub_neg_eq_add, reProj_oct_eq,
    map_add, octRe_one] at h47
  have hcoef := congr_arg octRe h47
  rw [octRe_smul_one, map_zero] at hcoef
  norm_num at hcoef

/-- Ordinary composition of two right para-linear maps need not be right para-linear
(`251103Oselfadjoint.tex:554-566`). -/
theorem exists_rightParaLinearMap_comp_not_isRightParaLinear :
    ∃ f g : RightParaLinearMap DivisionOctonionReal DivisionOctonionReal,
      ¬ IsRightParaLinear (f.toLinearMap.comp g.toLinearMap) :=
  ⟨leftMulParaMap DivisionOctonionReal (octBasis 1),
    leftMulParaMap DivisionOctonionReal (octBasis 2),
    not_isRightParaLinear_comp_leftMulParaMap⟩

/-- Inner-product adjoint obstruction (`251103Oselfadjoint.tex:557-566`): for `T = L_{e_2}` and
`y = e_1` on `Reg 𝕆`, the functional `x ↦ \overline{y} * T(x)` fails right para-linearity. -/
theorem not_isRightParaLinear_star_mul_apply :
    ¬ IsRightParaLinear
      ((LeftOctModule.octSMulLeft (M := DivisionOctonionReal) (star (octBasis 1))).comp
        (leftMulParaMap DivisionOctonionReal (octBasis 2)).toLinearMap) := by
  have hstar : star (octBasis 1) = -octBasis 1 := star_octBasis_succ 0
  rw [hstar, isRightParaLinear_iff]
  intro h
  apply not_isRightParaLinear_comp_leftMulParaMap
  rw [isRightParaLinear_iff]
  intro p x
  have hpx := h p x
  have hneg :
      ((LeftOctModule.octSMulLeft (M := DivisionOctonionReal) (-octBasis 1)).comp
          (leftMulParaMap DivisionOctonionReal (octBasis 2)).toLinearMap) =
        -((leftMulParaMap DivisionOctonionReal (octBasis 1)).toLinearMap.comp
          (leftMulParaMap DivisionOctonionReal (octBasis 2)).toLinearMap) :=
    LinearMap.ext fun z ↦ by simp
  rw [hneg, secondRightAssoc_neg_map, map_neg, neg_eq_zero] at hpx
  exact hpx

end LeftMulAndObstruction

/-! ### Section 3.1: Definition 3.1 (Regular Composition) -/

section RegularCompositionDef

variable {M M' M'' : Type*}
  [AddCommGroup M] [Module ℝ M] [RightOctModule M]
  [AddCommGroup M'] [Module ℝ M'] [RightOctModule M']
  [AddCommGroup M''] [Module ℝ M''] [OctBimodule M'']

/-- Underlying `ℝ`-linear map of the regular composition `f ⊚ g` (`251103Oselfadjoint.tex:580`,
`\label{def:regular_composition}`):
`(f ⊚ g)(x) := ∑_{i=0}^7 e_i ▹ Re(f(g(x ◃ \overline{e_i})))`. -/
noncomputable def regCompLinear (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') : M →ₗ[ℝ] M'' where
  toFun x := ∑ i : Fin 8, octBasis i ▹ reProj (f (g (x ◃ star (octBasis i))))
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, ← Finset.smul_sum]

theorem regCompLinear_apply (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') (x : M) :
    regCompLinear f g x =
      ∑ i : Fin 8, octBasis i ▹ reProj (f (g (x ◃ star (octBasis i)))) := by rfl

/-- Right-basis form `(f ⊚ g)(x) = ∑_{i=0}^7 Re(f(g(x ◃ \overline{e_i}))) ◃ e_i`. -/
theorem regCompLinear_eq_sum_octSMulRight (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M')
    (x : M) :
    regCompLinear f g x =
      ∑ i : Fin 8, reProj (f (g (x ◃ star (octBasis i)))) ◃ octBasis i := by
  rw [regCompLinear_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact mem_reSubmodule_iff_comm.mp (reProj_mem _) (octBasis i)

private theorem regCompLinear_paraComp_eq (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') :
    ((reProj (M := M'')).comp (f.toLinearMap.comp g) = paraCompRe (regCompLinear f g)) ∧
    ∀ i : Fin 7,
      -((reProj (M := M'')).comp (f.toLinearMap.comp
          (g.comp ((RightOctModule.octSMulRight (M := M)).flip (octBasis i.succ))))) =
        paraCompIm (regCompLinear f g) i := by
  refine eq_paraComp_of_decomp (regCompLinear f g)
    ((reProj (M := M'')).comp (f.toLinearMap.comp g))
    (fun i ↦ -((reProj (M := M'')).comp (f.toLinearMap.comp
      (g.comp ((RightOctModule.octSMulRight (M := M)).flip (octBasis i.succ))))))
    (fun x ↦ reProj_mem _)
    (fun i x ↦ (reSubmodule M'').neg_mem (reProj_mem _))
    (fun x ↦ ?_)
  rw [regCompLinear_eq_sum_octSMulRight, Fin.sum_univ_succ, octBasis_zero, star_one,
    octSMulRight_one, octSMulRight_one]
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.flip_apply,
    RightParaLinearMap.coe_toLinearMap_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_octBasis_succ, octSMulRight_neg_right, map_neg, map_neg, map_neg]

/-- Defining equation (3.1) (`251103Oselfadjoint.tex:576`, `\label{eq:regular_comp}`) on
`regCompLinear`: `Re((f ⊚ g)(x)) = Re(f(g(x)))`. -/
theorem reProj_regCompLinear_apply (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') (x : M) :
    reProj (regCompLinear f g x) = reProj (f (g x)) := by
  have h := DFunLike.congr_fun (regCompLinear_paraComp_eq f g).1 x
  simpa using h.symm

/-- `regCompLinear f g` is right para-linear (`Definition 3.1`,
`251103Oselfadjoint.tex:573-581`). -/
theorem isRightParaLinear_regCompLinear (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') :
    IsRightParaLinear (regCompLinear f g) := by
  rw [isRightParaLinear_iff_paraCompIm]
  intro i x
  rcases regCompLinear_paraComp_eq f g with ⟨hre, him⟩
  have hi := DFunLike.congr_fun (him i) x
  have hr := DFunLike.congr_fun hre (x ◃ octBasis i.succ)
  rw [← hi, ← hr]
  rfl

/-- Definition 3.1 (`251103Oselfadjoint.tex:571-582`, `\label{def:regular_composition}`):
the *regular composition* `f ⊚ g ∈ Hom_{RO}(M, M'')` of a right para-linear map
`f : RightParaLinearMap M' M''` and a real-linear map `g : M →ₗ[ℝ] M'`. -/
noncomputable def regComp (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') :
    RightParaLinearMap M M'' where
  toLinearMap := regCompLinear f g
  paraLinear' := isRightParaLinear_regCompLinear f g

/-- Scoped notation `f ⊚ g` for regular composition (`251103Oselfadjoint.tex:573`). -/
scoped infixl:70 " ⊚ " => regComp

@[simp]
theorem toLinearMap_regComp (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') :
    (regComp f g).toLinearMap = regCompLinear f g := by rfl

theorem regComp_apply (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') (x : M) :
    regComp f g x = ∑ i : Fin 8, octBasis i ▹ reProj (f (g (x ◃ star (octBasis i)))) := by rfl

/-- Right-basis explicit formula `(f ⊚ g)(x) = ∑_{i=0}^7 Re(f(g(x ◃ \overline{e_i}))) ◃ e_i`. -/
theorem regComp_eq_sum_octSMulRight (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') (x : M) :
    regComp f g x = ∑ i : Fin 8, reProj (f (g (x ◃ star (octBasis i)))) ◃ octBasis i :=
  regCompLinear_eq_sum_octSMulRight f g x

/-- Equation (3.1) (`251103Oselfadjoint.tex:575-577`, `\label{eq:regular_comp}`):
`Re((f ⊚ g)(x)) = Re(f(g(x)))` for every `x ∈ M`. -/
@[simp]
theorem reProj_regComp_apply (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') (x : M) :
    reProj (regComp f g x) = reProj (f (g x)) :=
  reProj_regCompLinear_apply f g x

/-- Uniqueness in Definition 3.1 (`251103Oselfadjoint.tex:573-577`): `f ⊚ g` is the unique
right para-linear map `h : RightParaLinearMap M M''` satisfying `Re(h(x)) = Re(f(g(x)))` for all
`x ∈ M`. -/
theorem eq_regComp_iff_reProj_eq {h : RightParaLinearMap M M''}
    (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') :
    h = regComp f g ↔ ∀ x : M, reProj (h x) = reProj (f (g x)) := by
  constructor
  · rintro rfl x
    exact reProj_regComp_apply f g x
  · intro hh
    exact RightParaLinearMap.ext_reProj fun x ↦ (hh x).trans (reProj_regComp_apply f g x).symm

theorem regComp_add_left (f₁ f₂ : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') :
    regComp (f₁ + f₂) g = regComp f₁ g + regComp f₂ g := by
  refine RightParaLinearMap.ext_reProj fun x ↦ ?_
  simp [map_add]

theorem regComp_add_right (f : RightParaLinearMap M' M'') (g₁ g₂ : M →ₗ[ℝ] M') :
    regComp f (g₁ + g₂) = regComp f g₁ + regComp f g₂ := by
  refine RightParaLinearMap.ext_reProj fun x ↦ ?_
  simp [map_add]

theorem regComp_neg_left (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') :
    regComp (-f) g = -regComp f g := by
  refine RightParaLinearMap.ext_reProj fun x ↦ ?_
  simp

theorem regComp_neg_right (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') :
    regComp f (-g) = -regComp f g := by
  refine RightParaLinearMap.ext_reProj fun x ↦ ?_
  simp

theorem regComp_sub_left (f₁ f₂ : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') :
    regComp (f₁ - f₂) g = regComp f₁ g - regComp f₂ g := by
  refine RightParaLinearMap.ext_reProj fun x ↦ ?_
  simp [map_sub]

theorem regComp_sub_right (f : RightParaLinearMap M' M'') (g₁ g₂ : M →ₗ[ℝ] M') :
    regComp f (g₁ - g₂) = regComp f g₁ - regComp f g₂ := by
  refine RightParaLinearMap.ext_reProj fun x ↦ ?_
  simp [map_sub]

theorem regComp_smul_left (r : ℝ) (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') :
    regComp (r • f) g = r • regComp f g := by
  refine RightParaLinearMap.ext_reProj fun x ↦ ?_
  simp

theorem regComp_smul_right (r : ℝ) (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') :
    regComp f (r • g) = r • regComp f g := by
  refine RightParaLinearMap.ext_reProj fun x ↦ ?_
  simp

@[simp]
theorem regComp_zero_left (g : M →ₗ[ℝ] M') :
    regComp (0 : RightParaLinearMap M' M'') g = 0 := by
  refine RightParaLinearMap.ext_reProj fun x ↦ ?_
  simp

@[simp]
theorem regComp_zero_right (f : RightParaLinearMap M' M'') :
    regComp f (0 : M →ₗ[ℝ] M') = 0 := by
  refine RightParaLinearMap.ext_reProj fun x ↦ ?_
  simp

@[simp]
theorem regComp_id_right (f : RightParaLinearMap M' M'') :
    regComp f (LinearMap.id : M' →ₗ[ℝ] M') = f := by
  refine RightParaLinearMap.ext_reProj fun x ↦ ?_
  simp

end RegularCompositionDef

section RegularCompositionPara

variable {M M' M'' : Type*}
  [AddCommGroup M] [Module ℝ M] [RightOctModule M]
  [AddCommGroup M'] [Module ℝ M'] [OctBimodule M']
  [AddCommGroup M''] [Module ℝ M''] [OctBimodule M'']

@[simp]
theorem regComp_id_left (g : RightParaLinearMap M M') :
    regComp (RightParaLinearMap.id M') g.toLinearMap = g := by
  refine RightParaLinearMap.ext_reProj fun x ↦ ?_
  simp

/-- Regular composition restricted to two bundled right para-linear maps (`Remark 3.4`,
`251103Oselfadjoint.tex:628`). -/
noncomputable def regCompPara (f : RightParaLinearMap M' M'') (g : RightParaLinearMap M M') :
    RightParaLinearMap M M'' :=
  regComp f g.toLinearMap

theorem regCompPara_def (f : RightParaLinearMap M' M'') (g : RightParaLinearMap M M') :
    regCompPara f g = regComp f g.toLinearMap := by rfl

theorem regCompPara_apply (f : RightParaLinearMap M' M'') (g : RightParaLinearMap M M') (x : M) :
    regCompPara f g x = regComp f g.toLinearMap x := by rfl

/-- Regular composition of bundled right para-linear maps as an `ℝ`-bilinear map. -/
noncomputable def regCompParaLinear :
    RightParaLinearMap M' M'' →ₗ[ℝ] RightParaLinearMap M M' →ₗ[ℝ] RightParaLinearMap M M'' where
  toFun f :=
    { toFun g := regComp f g.toLinearMap
      map_add' g₁ g₂ := regComp_add_right f g₁.toLinearMap g₂.toLinearMap
      map_smul' r g := regComp_smul_right r f g.toLinearMap }
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ regComp_add_left f₁ f₂ g.toLinearMap
  map_smul' r f := LinearMap.ext fun g ↦ regComp_smul_left r f g.toLinearMap

@[simp]
theorem regCompParaLinear_apply (f : RightParaLinearMap M' M'') (g : RightParaLinearMap M M') :
    regCompParaLinear f g = regComp f g.toLinearMap := by rfl

end RegularCompositionPara

/-! ### Section 3.2: Definition 3.2, Lemma 3.3, and Erratum #4 (Composition Associator) -/

section CompositionAssociator

variable {M M' M'' : Type*}
  [AddCommGroup M] [Module ℝ M] [RightOctModule M]
  [AddCommGroup M'] [Module ℝ M'] [RightOctModule M']
  [AddCommGroup M''] [Module ℝ M''] [OctBimodule M'']

/-- Definition 3.2 (`251103Oselfadjoint.tex:584-591`, `\label{def:associator}`):
the *composition associator* `[f, g, x]_⊚ := (f ⊚ g)(x) - f(g(x))`. -/
noncomputable def compAssoc (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') (x : M) : M'' :=
  regComp f g x - f (g x)

theorem compAssoc_def (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') (x : M) :
    compAssoc f g x = regComp f g x - f (g x) := by rfl

theorem regComp_apply_eq_add_compAssoc (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M')
    (x : M) :
    regComp f g x = f (g x) + compAssoc f g x := by
  rw [compAssoc_def]
  abel

/-- Vanishing of `compAssoc f g x` is equivalent to `(f ⊚ g)(x) = f(g(x))`
(`251103Oselfadjoint.tex:626`). -/
theorem compAssoc_eq_zero_iff (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') (x : M) :
    compAssoc f g x = 0 ↔ regComp f g x = f (g x) :=
  sub_eq_zero

/-- The composition associator has zero real part: `Re([f, g, x]_⊚) = 0`. -/
@[simp]
theorem reProj_compAssoc (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') (x : M) :
    reProj (compAssoc f g x) = 0 := by
  rw [compAssoc_def, map_sub, reProj_regComp_apply, sub_self]

@[simp]
theorem compAssoc_zero_left (g : M →ₗ[ℝ] M') (x : M) :
    compAssoc (0 : RightParaLinearMap M' M'') g x = 0 := by
  simp [compAssoc_def]

@[simp]
theorem compAssoc_zero_right (f : RightParaLinearMap M' M'') (x : M) :
    compAssoc f (0 : M →ₗ[ℝ] M') x = 0 := by
  simp [compAssoc_def]

@[simp]
theorem compAssoc_zero_arg (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') :
    compAssoc f g 0 = 0 := by
  simp [compAssoc_def]

theorem compAssoc_add_left (f₁ f₂ : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') (x : M) :
    compAssoc (f₁ + f₂) g x = compAssoc f₁ g x + compAssoc f₂ g x := by
  simp only [compAssoc_def, regComp_add_left, RightParaLinearMap.add_apply]
  abel

theorem compAssoc_add_right (f : RightParaLinearMap M' M'') (g₁ g₂ : M →ₗ[ℝ] M') (x : M) :
    compAssoc f (g₁ + g₂) x = compAssoc f g₁ x + compAssoc f g₂ x := by
  simp only [compAssoc_def, regComp_add_right, RightParaLinearMap.add_apply, LinearMap.add_apply,
    map_add]
  abel

theorem compAssoc_add_arg (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') (x y : M) :
    compAssoc f g (x + y) = compAssoc f g x + compAssoc f g y := by
  simp only [compAssoc_def, map_add]
  abel

theorem compAssoc_smul_left (r : ℝ) (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') (x : M) :
    compAssoc (r • f) g x = r • compAssoc f g x := by
  simp only [compAssoc_def, regComp_smul_left, RightParaLinearMap.smul_apply, smul_sub]

theorem compAssoc_smul_right (r : ℝ) (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') (x : M) :
    compAssoc f (r • g) x = r • compAssoc f g x := by
  simp only [compAssoc_def, regComp_smul_right, RightParaLinearMap.smul_apply,
    LinearMap.smul_apply, map_smul, smul_sub]

theorem compAssoc_smul_arg (r : ℝ) (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') (x : M) :
    compAssoc f g (r • x) = r • compAssoc f g x := by
  simp only [compAssoc_def, map_smul, smul_sub]

/-- Lemma 3.3 (`251103Oselfadjoint.tex:601-624`, `\label{lem:associator_formula}`):
for any right para-linear map `f : RightParaLinearMap M' M''` and real-linear map `g : M →ₗ[ℝ] M'`,
`[f, g, x]_⊚ = ∑_{i=0}^7 e_i ▹ Re(f(B_{e_i}(g, x)))`. -/
theorem compAssoc_eq_sum (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') (x : M) :
    compAssoc f g x =
      ∑ i : Fin 8, octBasis i ▹ reProj (f (secondRightAssoc (octBasis i) g x)) := by
  rw [compAssoc_def, regComp_apply]
  conv_lhs => rhs; rw [f.eq_sum_octBasis_reProj (g x)]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← octSMulLeft_sub_right, ← map_sub, ← map_sub]
  have hb : g (x ◃ star (octBasis i)) - g x ◃ star (octBasis i) =
      secondRightAssoc (octBasis i) g x := by
    rw [secondRightAssoc_star (octBasis i) g x, secondRightAssoc_def, neg_sub]
  rw [hb]

/-- Imaginary-basis form of Lemma 3.3 (`i = 1, ..., 7`, omitting the vanishing `i = 0` term):
`[f, g, x]_⊚ = ∑_{i=1}^7 e_i ▹ Re(f(B_{e_i}(g, x)))`. -/
theorem compAssoc_eq_sum_succ (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M') (x : M) :
    compAssoc f g x =
      ∑ i : Fin 7, octBasis i.succ ▹ reProj (f (secondRightAssoc (octBasis i.succ) g x)) := by
  rw [compAssoc_eq_sum, Fin.sum_univ_succ, octBasis_zero, secondRightAssoc_one, map_zero, map_zero,
    octSMulLeft_zero_right, zero_add]

/-- Right-multiplied imaginary-basis form of Lemma 3.3:
`[f, g, x]_⊚ = ∑_{i=1}^7 Re(f(B_{e_i}(g, x))) ◃ e_i`. -/
theorem compAssoc_eq_sum_octSMulRight (f : RightParaLinearMap M' M'') (g : M →ₗ[ℝ] M')
    (x : M) :
    compAssoc f g x =
      ∑ i : Fin 7, reProj (f (secondRightAssoc (octBasis i.succ) g x)) ◃ octBasis i.succ := by
  rw [compAssoc_eq_sum_succ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact mem_reSubmodule_iff_comm.mp (reProj_mem _) (octBasis i.succ)

end CompositionAssociator

section Erratum4Counterexample

/-- The real-part projection `reProj : 𝕆 →ₗ[ℝ] 𝕆` is `ℝ`-linear but NOT right para-linear. -/
theorem not_isRightParaLinear_reProj_oct :
    ¬ IsRightParaLinear (reProj (M := DivisionOctonionReal)) := by
  rw [isRightParaLinear_iff]
  intro h
  have h1 := h (octBasis 1) (octBasis 1)
  have he11 : octBasis 1 * octBasis 1 = -1 := octBasis_succ_sq 0
  have hre1 : octRe (octBasis 1) = 0 := octRe_octBasis_succ 0
  simp only [secondRightAssoc_def, octSMulRight_oct_apply, he11, reProj_oct_eq, hre1, zero_smul,
    zero_mul, map_neg, octRe_one, one_smul, zero_sub, neg_neg] at h1
  have hre := congr_arg octRe h1
  rw [octRe_one, map_zero] at hre
  exact one_ne_zero hre

/-- Counterexample for `arXiv:2512.04707v1` Erratum #4 (`251103Oselfadjoint.tex:603`):
if `f : 𝕆 →ₗ[ℝ] 𝕆` is merely `ℝ`-linear (`f = reProj`) rather than right para-linear, and
`g = LinearMap.id`, then any right para-linear map `h` satisfying `Re(h(x)) = Re(f(g(x)))` has
`h(e_1) - f(g(e_1)) = e_1 ≠ 0`, whereas `∑_{i=0}^7 e_i ▹ Re(f(B_{e_i}(g, e_1))) = 0`. -/
theorem compAssoc_formula_counterexample_non_paraLinear :
    let f : DivisionOctonionReal →ₗ[ℝ] DivisionOctonionReal := reProj
    let g : DivisionOctonionReal →ₗ[ℝ] DivisionOctonionReal := LinearMap.id
    ¬ IsRightParaLinear f ∧
    ∀ h : RightParaLinearMap DivisionOctonionReal DivisionOctonionReal,
      (∀ x : DivisionOctonionReal, reProj (h x) = reProj (f (g x))) →
        h (octBasis 1) - f (g (octBasis 1)) ≠
          ∑ i : Fin 8, octBasis i ▹ reProj (f (secondRightAssoc (octBasis i) g (octBasis 1))) := by
  intro f g
  refine ⟨not_isRightParaLinear_reProj_oct, fun h hh ↦ ?_⟩
  have hid : h = RightParaLinearMap.id DivisionOctonionReal := by
    refine RightParaLinearMap.ext_reProj fun x ↦ ?_
    rw [hh x]
    simp [f, g]
  have hre1 : octRe (octBasis 1) = 0 := octRe_octBasis_succ 0
  have hlhs : h (octBasis 1) - f (g (octBasis 1)) = octBasis 1 := by
    rw [hid, RightParaLinearMap.id_apply]
    simp [f, g, hre1]
  have hrhs :
      (∑ i : Fin 8, octBasis i ▹ reProj (f (secondRightAssoc (octBasis i) g (octBasis 1)))) =
        0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hz : secondRightAssoc (octBasis i) g (octBasis 1) = 0 := by
      simp [g, secondRightAssoc_def]
    rw [hz, map_zero, map_zero, octSMulLeft_zero_right]
  rw [hlhs, hrhs]
  intro heq
  have hn : ‖octBasis 1‖ = (0 : ℝ) := by rw [heq, norm_zero]
  rw [norm_octBasis] at hn
  exact one_ne_zero hn

end Erratum4Counterexample

/-! ### Section 3.3: Lemma 3.5 (Vanishing of the Composition Associator) -/

section VanishingAssociator

section Part1

variable {M M' M'' : Type*}
  [AddCommGroup M] [Module ℝ M] [RightOctModule M]
  [AddCommGroup M'] [Module ℝ M'] [RightOctModule M']
  [AddCommGroup M''] [Module ℝ M''] [OctBimodule M'']

/-- Lemma 3.5(1) (`251103Oselfadjoint.tex:645`, `\label{thm:vanishing_associator}`):
if `g` is right `𝕆`-linear, then `[f, g, x]_⊚ = 0`. -/
theorem compAssoc_eq_zero_of_isRightOctLinear_right
    (f : RightParaLinearMap M' M'') {g : M →ₗ[ℝ] M'} (hg : IsRightOctLinear g) (x : M) :
    compAssoc f g x = 0 := by
  rw [compAssoc_eq_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [isRightOctLinear_iff_secondRightAssoc_eq_zero.mp hg (octBasis i) x, map_zero, map_zero,
    octSMulLeft_zero_right]

/-- Lemma 3.5(1) (`251103Oselfadjoint.tex:642,645`):
if `g` is right `𝕆`-linear, then `(f ⊚ g)(x) = f(g(x))`. -/
theorem regComp_apply_of_isRightOctLinear_right
    (f : RightParaLinearMap M' M'') {g : M →ₗ[ℝ] M'} (hg : IsRightOctLinear g) (x : M) :
    regComp f g x = f (g x) :=
  (compAssoc_eq_zero_iff f g x).mp (compAssoc_eq_zero_of_isRightOctLinear_right f hg x)

end Part1

section Part2

variable {M M' M'' : Type*}
  [AddCommGroup M] [Module ℝ M] [OctBimodule M]
  [AddCommGroup M'] [Module ℝ M'] [OctBimodule M']
  [AddCommGroup M''] [Module ℝ M''] [OctBimodule M'']

/-- Lemma 3.5(2) (`251103Oselfadjoint.tex:646`, `\label{thm:vanishing_associator}`):
for right para-linear maps `f, g` and `x ∈ Re M`, `[f, g, x]_⊚ = 0`. -/
theorem compAssoc_eq_zero_of_mem_reSubmodule
    (f : RightParaLinearMap M' M'') (g : RightParaLinearMap M M') {x : M}
    (hx : x ∈ reSubmodule M) :
    compAssoc f g.toLinearMap x = 0 := by
  rw [compAssoc_eq_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [g.secondRightAssoc_eq_zero_of_mem_reSubmodule hx (octBasis i), map_zero, map_zero,
    octSMulLeft_zero_right]

/-- Lemma 3.5(2) (`251103Oselfadjoint.tex:642,646`):
for right para-linear maps `f, g` and `x ∈ Re M`, `(f ⊚ g)(x) = f(g(x))`. -/
theorem regComp_apply_of_mem_reSubmodule
    (f : RightParaLinearMap M' M'') (g : RightParaLinearMap M M') {x : M}
    (hx : x ∈ reSubmodule M) :
    regComp f g.toLinearMap x = f (g x) :=
  (compAssoc_eq_zero_iff f g.toLinearMap x).mp (compAssoc_eq_zero_of_mem_reSubmodule f g hx)

end Part2

section Part3

variable {M M' M'' : Type*}
  [AddCommGroup M] [Module ℝ M] [RightOctModule M]
  [AddCommGroup M'] [Module ℝ M'] [OctBimodule M']
  [AddCommGroup M''] [Module ℝ M''] [OctBimodule M'']

/-- Lemma 3.5(3) (`251103Oselfadjoint.tex:647,652-655`, `\label{thm:vanishing_associator}`):
if `f` is right `𝕆`-linear and `g` is right para-linear, then `[f, g, x]_⊚ = 0`. -/
theorem compAssoc_eq_zero_of_isRightOctLinear_left
    {f : RightParaLinearMap M' M''} (hf : IsRightOctLinear f.toLinearMap)
    (g : RightParaLinearMap M M') (x : M) :
    compAssoc f g.toLinearMap x = 0 := by
  rw [compAssoc_eq_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← f.coe_toLinearMap_apply, ← hf.map_reProj, g.reProj_secondRightAssoc, map_zero,
    octSMulLeft_zero_right]

/-- Lemma 3.5(3) (`251103Oselfadjoint.tex:642,647`):
if `f` is right `𝕆`-linear and `g` is right para-linear, then `(f ⊚ g)(x) = f(g(x))`. -/
theorem regComp_apply_of_isRightOctLinear_left
    {f : RightParaLinearMap M' M''} (hf : IsRightOctLinear f.toLinearMap)
    (g : RightParaLinearMap M M') (x : M) :
    regComp f g.toLinearMap x = f (g x) :=
  (compAssoc_eq_zero_iff f g.toLinearMap x).mp
    (compAssoc_eq_zero_of_isRightOctLinear_left hf g x)

end Part3

section CombinedLemma35

variable {M M' M'' : Type*}
  [AddCommGroup M] [Module ℝ M] [OctBimodule M]
  [AddCommGroup M'] [Module ℝ M'] [OctBimodule M']
  [AddCommGroup M''] [Module ℝ M''] [OctBimodule M'']

/-- Lemma 3.5 (`251103Oselfadjoint.tex:639-649`, `\label{thm:vanishing_associator}`):
combined three-condition vanishing theorem for `[f, g, x]_⊚` and `(f ⊚ g)(x) = f(g(x))`. -/
theorem compAssoc_vanishing
    (f : RightParaLinearMap M' M'') (g : RightParaLinearMap M M') (x : M)
    (h : IsRightOctLinear g.toLinearMap ∨ x ∈ reSubmodule M ∨ IsRightOctLinear f.toLinearMap) :
    compAssoc f g.toLinearMap x = 0 ∧ regComp f g.toLinearMap x = f (g x) := by
  rcases h with hg | hx | hf
  · exact ⟨compAssoc_eq_zero_of_isRightOctLinear_right f hg x,
      regComp_apply_of_isRightOctLinear_right f hg x⟩
  · exact ⟨compAssoc_eq_zero_of_mem_reSubmodule f g hx,
      regComp_apply_of_mem_reSubmodule f g hx⟩
  · exact ⟨compAssoc_eq_zero_of_isRightOctLinear_left hf g x,
      regComp_apply_of_isRightOctLinear_left hf g x⟩

end CombinedLemma35

end VanishingAssociator

/-! ### Section 3.4 & Section 5.2: Lemma 3.6, Erratum #5, and Eq. (5.8)–(5.9) -/

section LeftMulRegularComp

variable {M M' : Type*}
  [AddCommGroup M] [Module ℝ M] [OctBimodule M]
  [AddCommGroup M'] [Module ℝ M'] [OctBimodule M']

/-- Lemma 3.6, Eq. (3.3) (`251103Oselfadjoint.tex:671`, `\label{lem:Rp prop 2}`):
`L_p ⊚ f = p ⊙ f` for all `p ∈ 𝕆` and `f ∈ Hom_{RO}(M, M')`. -/
theorem regComp_leftMulParaMap_left (p : DivisionOctonionReal) (f : RightParaLinearMap M M') :
    regComp (leftMulParaMap M' p) f.toLinearMap = p ▹ f := by
  refine RightParaLinearMap.ext_reSubmodule fun u hu ↦ ?_
  rw [regComp_apply_of_mem_reSubmodule (leftMulParaMap M' p) f hu, leftMulParaMap_apply,
    f.octSMulLeft_apply_of_mem_reSubmodule p hu]

/-- Lemma 3.6, Eq. (3.2) (`251103Oselfadjoint.tex:670`, `\label{lem:Rp prop 2}`):
`[L_p, f, x]_⊚ = B_p(f, x)` for all `p ∈ 𝕆`, `f ∈ Hom_{RO}(M, M')`, and `x ∈ M`. -/
theorem compAssoc_leftMulParaMap_left (p : DivisionOctonionReal) (f : RightParaLinearMap M M')
    (x : M) :
    compAssoc (leftMulParaMap M' p) f.toLinearMap x = secondRightAssoc p f.toLinearMap x := by
  rw [compAssoc_def, regComp_leftMulParaMap_left, RightParaLinearMap.octSMulLeft_apply,
    RightParaLinearMap.coe_toLinearMap_apply, leftMulParaMap_apply, add_sub_cancel_left]

/-- Lemma 3.6, corrected Eq. (3.5) (`251103Oselfadjoint.tex:673,976,988`, Erratum #5):
`f ⊚ L_p = f ⊙ p` (rather than `p ⊙ f`) for all `p ∈ 𝕆` and `f ∈ Hom_{RO}(M, M')`. -/
theorem regComp_leftMulParaMap_right (f : RightParaLinearMap M M') (p : DivisionOctonionReal) :
    regComp f (leftMulParaMap M p).toLinearMap = f ◃ p := by
  refine RightParaLinearMap.ext_reSubmodule fun u hu ↦ ?_
  rw [regComp_apply_of_mem_reSubmodule f (leftMulParaMap M p) hu, leftMulParaMap_apply,
    f.map_octSMulLeft_of_mem_reSubmodule hu p, f.octSMulRight_apply_of_mem_reSubmodule p hu]

/-- Lemma 3.6, Eq. (3.4) (`251103Oselfadjoint.tex:672`, `\label{lem:Rp prop 2}`):
`[f, L_p, x]_⊚ = -B_p(f, x)` for all `p ∈ 𝕆`, `f ∈ Hom_{RO}(M, M')`, and `x ∈ M`. -/
theorem compAssoc_leftMulParaMap_right (f : RightParaLinearMap M M') (p : DivisionOctonionReal)
    (x : M) :
    compAssoc f (leftMulParaMap M p).toLinearMap x = -secondRightAssoc p f.toLinearMap x := by
  rw [compAssoc_def, regComp_leftMulParaMap_right, RightParaLinearMap.octSMulRight_apply,
    leftMulParaMap_toLinearMap, sub_sub_cancel_left]

end LeftMulRegularComp

section Erratum5Counterexample

/-- Counterexample for `arXiv:2512.04707v1` Erratum #5 (`251103Oselfadjoint.tex:673`):
on `M = DivisionOctonionReal`, with `f = L_{e_1}` and `p = e_2`, `f ⊚ L_p ≠ p ⊙ f`
(at `1 ∈ Re 𝕆`, `(f ⊚ L_{e_2})(1) = e_3` whereas `(e_2 ⊙ f)(1) = -e_3`). -/
theorem regComp_leftMulParaMap_right_counterexample :
    let f := leftMulParaMap DivisionOctonionReal (octBasis 1)
    let p := octBasis 2
    regComp f (leftMulParaMap DivisionOctonionReal p).toLinearMap ≠ p ▹ f := by
  intro f p heq
  have h1_mem : (1 : DivisionOctonionReal) ∈ reSubmodule DivisionOctonionReal := by
    rw [mem_reSubmodule_iff_comm]
    intro q
    simp
  have h1 := DFunLike.congr_fun heq 1
  rw [regComp_leftMulParaMap_right,
    RightParaLinearMap.octSMulRight_apply_of_mem_reSubmodule f p h1_mem,
    RightParaLinearMap.octSMulLeft_apply_of_mem_reSubmodule p f h1_mem] at h1
  simp only [f, p, leftMulParaMap_apply, octSMulLeft_oct_apply, octSMulRight_oct_apply,
    mul_one] at h1
  rcases octBasis_mul_fano with ⟨f123, _⟩
  have he21 : octBasis 2 * octBasis 1 = -octBasis 3 :=
    (octBasis_fano_line_rels (i := 0) (j := 1) (k := 2) f123).1
  rw [f123, he21] at h1
  have h2 : (2 : ℝ) • octBasis 3 = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h1
  have h3 : octBasis 3 = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hn : ‖octBasis 3‖ = (0 : ℝ) := by rw [h3, norm_zero]
  rw [norm_octBasis] at hn
  exact one_ne_zero hn

end Erratum5Counterexample

section TripleOperatorAssociator

variable {M M' M'' M''' : Type*}
  [AddCommGroup M] [Module ℝ M] [OctBimodule M]
  [AddCommGroup M'] [Module ℝ M'] [OctBimodule M']
  [AddCommGroup M''] [Module ℝ M''] [OctBimodule M'']
  [AddCommGroup M'''] [Module ℝ M'''] [OctBimodule M''']

/-- On elements `u ∈ Re M`, the operator real part `reProj F` of `F ∈ Hom_{RO}(M, M')` evaluates
pointwise as `(reProj F)(u) = reProj (F u)` (`251103Oselfadjoint.tex:953-954`). -/
theorem RightParaLinearMap.reProj_apply_of_mem_reSubmodule
    (F : RightParaLinearMap M M') {u : M} (hu : u ∈ reSubmodule M) :
    (reProj F) u = reProj (F u) := by
  rw [reProj_eq_formula F, reProj_eq_formula (F u), RightParaLinearMap.sub_apply,
    RightParaLinearMap.smul_apply, RightParaLinearMap.smul_apply]
  congr 2
  have hsum : (∑ i : Fin 7, (octBasis i.succ ▹ F) ◃ octBasis i.succ) u =
      ∑ i : Fin 7, ((octBasis i.succ ▹ F) ◃ octBasis i.succ) u := by
    let evalU : RightParaLinearMap M M' →+ M' :=
      { toFun G := G u
        map_zero' := by rfl
        map_add' _ _ := by rfl }
    exact map_sum evalU (fun i : Fin 7 ↦ (octBasis i.succ ▹ F) ◃ octBasis i.succ) Finset.univ
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RightParaLinearMap.octSMulRight_apply_of_mem_reSubmodule _ (octBasis i.succ) hu,
    RightParaLinearMap.octSMulLeft_apply_of_mem_reSubmodule (octBasis i.succ) F hu]

/-- Remark in Section 5.2 (`251103Oselfadjoint.tex:953`): in general (outside `Re M`),
`(reProj f)(x) ≠ reProj (f x)` (witnessed by `f = id` on `𝕆` at `x = e_1`). -/
theorem RightParaLinearMap.reProj_apply_ne_reProj_example :
    (reProj (RightParaLinearMap.id DivisionOctonionReal)) (octBasis 1) ≠
      reProj (RightParaLinearMap.id DivisionOctonionReal (octBasis 1)) := by
  have hid_mem : RightParaLinearMap.id DivisionOctonionReal ∈
      reSubmodule (RightParaLinearMap DivisionOctonionReal DivisionOctonionReal) := by
    rw [mem_reSubmodule_rightParaLinearMap_iff, isRightOctLinear_iff]
    intro p x
    simp
  have hre1 : octRe (octBasis 1) = 0 := octRe_octBasis_succ 0
  rw [reProj_eq_self_of_mem hid_mem, RightParaLinearMap.id_apply, reProj_oct_eq,
    hre1, zero_smul]
  intro heq
  have hn : ‖octBasis 1‖ = (0 : ℝ) := by rw [heq, norm_zero]
  rw [norm_octBasis] at hn
  exact one_ne_zero hn

/-- Equation (5.8) (`251103Oselfadjoint.tex:947`): the operator triple associator
`[f, g, h] := (f ⊚ g) ⊚ h - f ⊚ (g ⊚ h)` of three right para-linear maps. -/
noncomputable def regCompTripleAssoc
    (f : RightParaLinearMap M'' M''') (g : RightParaLinearMap M' M'')
    (h : RightParaLinearMap M M') : RightParaLinearMap M M''' :=
  regComp (regComp f g.toLinearMap) h.toLinearMap -
    regComp f (regComp g h.toLinearMap).toLinearMap

theorem regCompTripleAssoc_def
    (f : RightParaLinearMap M'' M''') (g : RightParaLinearMap M' M'')
    (h : RightParaLinearMap M M') :
    regCompTripleAssoc f g h =
      regComp (regComp f g.toLinearMap) h.toLinearMap -
        regComp f (regComp g h.toLinearMap).toLinearMap := by rfl

theorem regCompTripleAssoc_apply
    (f : RightParaLinearMap M'' M''') (g : RightParaLinearMap M' M'')
    (h : RightParaLinearMap M M') (x : M) :
    regCompTripleAssoc f g h x =
      regComp (regComp f g.toLinearMap) h.toLinearMap x -
        regComp f (regComp g h.toLinearMap).toLinearMap x := by rfl

/-- Equation (5.9) (`251103Oselfadjoint.tex:951`, `\label{eq:re [fgh]=0}`):
`Re [f, g, h] = 0` in the `𝕆`-bimodule `RightParaLinearMap M M'''`. -/
@[simp]
theorem reProj_regComp_assoc_eq_zero
    (f : RightParaLinearMap M'' M''') (g : RightParaLinearMap M' M'')
    (h : RightParaLinearMap M M') :
    reProj (regCompTripleAssoc f g h) = 0 := by
  refine RightParaLinearMap.ext_reSubmodule fun u hu ↦ ?_
  rw [RightParaLinearMap.reProj_apply_of_mem_reSubmodule _ hu, regCompTripleAssoc_apply, map_sub,
    regComp_apply_of_mem_reSubmodule (regComp f g.toLinearMap) h hu, reProj_regComp_apply,
    regComp_apply_of_mem_reSubmodule f (regComp g h.toLinearMap) hu,
    regComp_apply_of_mem_reSubmodule g h hu, g.coe_toLinearMap_apply, sub_self,
    RightParaLinearMap.zero_apply]

/-- Algebraic identity `B_p(L_f, g) = [f, g, L_p]` (`251103Oselfadjoint.tex:971-977`). -/
theorem secondRightAssoc_regCompParaLinear_left
    (p : DivisionOctonionReal) (f : RightParaLinearMap M' M'') (g : RightParaLinearMap M M') :
    secondRightAssoc p (regCompParaLinear f) g =
      regCompTripleAssoc f g (leftMulParaMap M p) := by
  rw [secondRightAssoc_def, regCompParaLinear_apply, regCompParaLinear_apply,
    ← regComp_leftMulParaMap_right (regComp f g.toLinearMap) p,
    ← regComp_leftMulParaMap_right g p, regCompTripleAssoc_def]

/-- Left regular composition `g ↦ f ⊚ g` is right para-linear (`251103Oselfadjoint.tex:967-980`). -/
theorem isRightParaLinear_regCompParaLinear_left (f : RightParaLinearMap M' M'') :
    IsRightParaLinear (regCompParaLinear (M := M) f) := by
  rw [isRightParaLinear_iff]
  intro p g
  rw [secondRightAssoc_regCompParaLinear_left, reProj_regComp_assoc_eq_zero]

/-- Algebraic identity `A_p(f, R_g) = [L_p, f, g]` (`251103Oselfadjoint.tex:981-983`). -/
theorem secondLeftAssoc_regCompParaLinear_right
    (p : DivisionOctonionReal) (f : RightParaLinearMap M' M'') (g : RightParaLinearMap M M') :
    secondLeftAssoc p f (regCompParaLinear.flip g) =
      regCompTripleAssoc (leftMulParaMap M'' p) f g := by
  rw [secondLeftAssoc_def, LinearMap.flip_apply, LinearMap.flip_apply,
    regCompParaLinear_apply, regCompParaLinear_apply,
    ← regComp_leftMulParaMap_left p f, ← regComp_leftMulParaMap_left p (regComp f g.toLinearMap),
    regCompTripleAssoc_def]

/-- Right regular composition `f ↦ f ⊚ g` is left para-linear (`251103Oselfadjoint.tex:981-983`). -/
theorem isLeftParaLinear_regCompParaLinear_right (g : RightParaLinearMap M M') :
    IsLeftParaLinear ((regCompParaLinear (M'' := M'')).flip g) := by
  rw [isLeftParaLinear_iff]
  intro p f
  rw [secondLeftAssoc_regCompParaLinear_right, reProj_regComp_assoc_eq_zero]

end TripleOperatorAssociator

end Papers.arxiv_2512_04707
