module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Burnham-Schmidt, Nicolle González,
   "Pinnacles for complex reflection groups", arXiv:2510.03580,
   https://arxiv.org/abs/2510.03580, DOI: https://doi.org/10.1016/j.disc.2026.115222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.ComplexReflectionGroup.Monomial

/-!
# Complex Wreath Alphabet, Reverse-Lexicographic Order, and Root Slices

Complex wreath alphabet $I_n^m = \bigcup_{a=0}^{m-1} \xi^a [n] \subseteq \mathbb{C}$ with the
reverse-lexicographic total order $\xi^{m-1}(n) \prec \dots \prec 1$, multiplicative action of
`rootsOfUnity m ℂ`, norm projection $|P|$ (`wNormSet`), and root-exponent slices $\pi_i(P)$
(`piSlice`), formalized under standard Lean axioms.

## Main declarations

- `wreathBaseElem`, `norm_primRootUnits_coe`, `norm_wreathBaseElem`,
  `wreathBaseElem_injective`, `wreathFinset`, `WreathElem`, `WreathElem.mk`,
  `WreathElem.baseElem`, `WreathElem.toPair`, `WreathElem.expOf`, `WreathElem.coordOf`,
  `WreathElem.toPairEquiv`, `WreathElem.card_wreathElem`.
- `WreathElem.ordKey`, `instLinearOrderWreathElem`, `WreathElem.lt_iff`,
  `WreathElem.mk_lt_mk_iff`, `WreathElem.le_iff`, `WreathElem.mk_le_mk_iff`,
  `WreathElem.instMulActionRootsOfUnity`.
- `wNormSet`, `mem_wNormSet_iff_norm`, `card_wNormSet_le`, `card_wNormSet_piSlice`, `piSlice`,
  `piSlice_disjoint`, `biUnion_piSlice`, `card_eq_sum_card_piSlice`.

## Source correspondence

Corresponds to Section 2 of `Arxiv.tex` (`arXiv:2510.03580`,
lines 173–194, 340–344).
-/

@[expose] public section

namespace Papers.arxiv_2510_03580

open ComplexReflectionGroup

section WreathAlphabet

/-- The complex wreath alphabet element $\xi_m^a (x + 1) \in \mathbb{C}$, where
$\xi_m = e^{2\pi i / m}$. -/
noncomputable def wreathBaseElem (m n : ℕ) (a : Fin m) (x : Fin n) : ℂ :=
  ((primRootUnits m : ℂ) ^ a.val) * ((x.val : ℂ) + 1)

theorem wreathBaseElem_def (m n : ℕ) (a : Fin m) (x : Fin n) :
    wreathBaseElem m n a x = ((primRootUnits m : ℂ) ^ a.val) * ((x.val : ℂ) + 1) := rfl

/-- The Euclidean norm of `primRootUnits m` in `ℂ` equals `1` whenever `m ≠ 0`. -/
theorem norm_primRootUnits_coe (m : ℕ) (hm : m ≠ 0) : ‖(primRootUnits m : ℂ)‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one
    (by rw [val_primRootUnits, (isPrimitiveRoot_primRootComplex hm).pow_eq_one]) hm

@[simp, grind =] theorem norm_wreathBaseElem (m n : ℕ) (a : Fin m) (x : Fin n) :
    ‖wreathBaseElem m n a x‖ = (x.val : ℝ) + 1 := by
  have hm : m ≠ 0 := Nat.ne_of_gt a.pos
  rw [wreathBaseElem_def, norm_mul, norm_pow, norm_primRootUnits_coe m hm, one_pow, one_mul]
  have hreal : ((x.val : ℂ) + 1) = (((x.val : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- For `0 < m`, `wreathBaseElem m n` is injective on `Fin m × Fin n`. -/
theorem wreathBaseElem_injective {m n : ℕ} (hm : 0 < m) :
    Function.Injective (fun p : Fin m × Fin n ↦ wreathBaseElem m n p.1 p.2) := by
  rintro ⟨a₁, x₁⟩ ⟨a₂, x₂⟩ h
  have hx : (x₁.val : ℝ) + 1 = (x₂.val : ℝ) + 1 := by
    simpa only [norm_wreathBaseElem] using congrArg norm h
  have hx' : x₁ = x₂ := Fin.ext (by exact_mod_cast add_right_cancel hx)
  subst hx'
  have hne : ((x₁.val : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero x₁.val
  have hpow : (primRootUnits m : ℂ) ^ a₁.val = (primRootUnits m : ℂ) ^ a₂.val :=
    mul_right_cancel₀ hne h
  rw [val_primRootUnits] at hpow
  exact Prod.ext
    (Fin.ext ((isPrimitiveRoot_primRootComplex hm.ne').pow_inj a₁.isLt a₂.isLt hpow)) rfl

/-- The complex wreath alphabet $I_n^m \subseteq \mathbb{C}$ as a `Finset ℂ`. -/
noncomputable def wreathFinset (m n : ℕ) : Finset ℂ :=
  let _ := Classical.decEq ℂ
  (Finset.univ ×ˢ Finset.univ).image fun p : Fin m × Fin n ↦ wreathBaseElem m n p.1 p.2

theorem wreathFinset_def (m n : ℕ) :
    wreathFinset m n =
      (let _ := Classical.decEq ℂ
      (Finset.univ ×ˢ Finset.univ).image fun p : Fin m × Fin n ↦ wreathBaseElem m n p.1 p.2) :=
  rfl

@[simp, grind =] theorem mem_wreathFinset_iff {m n : ℕ} {z : ℂ} :
    z ∈ wreathFinset m n ↔ ∃ (a : Fin m) (x : Fin n), wreathBaseElem m n a x = z := by
  simp [wreathFinset]

/-- Cardinality of `wreathFinset m n` is `m * n` when `0 < m`. -/
theorem card_wreathFinset {m n : ℕ} (hm : 0 < m) : (wreathFinset m n).card = m * n := by
  classical
  rw [wreathFinset, Finset.card_image_of_injective _ (wreathBaseElem_injective hm),
    Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

/-- Elements of the complex wreath alphabet $I_n^m \subseteq \mathbb{C}$. -/
abbrev WreathElem (m n : ℕ) : Type := {z : ℂ // z ∈ wreathFinset m n}

namespace WreathElem

@[ext] theorem ext {m n : ℕ} {z₁ z₂ : WreathElem m n} (h : (z₁ : ℂ) = (z₂ : ℂ)) : z₁ = z₂ :=
  Subtype.ext h

/-- Construct a `WreathElem m n` from root exponent `a : Fin m` and coordinate `x : Fin n`. -/
noncomputable def mk {m n : ℕ} (a : Fin m) (x : Fin n) : WreathElem m n :=
  ⟨wreathBaseElem m n a x, mem_wreathFinset_iff.mpr ⟨a, x, rfl⟩⟩

@[simp, grind =] theorem val_mk {m n : ℕ} (a : Fin m) (x : Fin n) :
    ((mk a x : WreathElem m n) : ℂ) = wreathBaseElem m n a x := rfl

/-- For `0 < m`, `WreathElem.mk` is injective on `Fin m × Fin n`. -/
theorem mk_injective {m n : ℕ} (hm : 0 < m) :
    Function.Injective (fun p : Fin m × Fin n ↦ (mk p.1 p.2 : WreathElem m n)) :=
  fun _ _ h ↦ wreathBaseElem_injective hm (congrArg Subtype.val h)

@[simp, grind =] theorem mk_eq_mk_iff {m n : ℕ} {a₁ a₂ : Fin m} {x₁ x₂ : Fin n} :
    mk a₁ x₁ = mk a₂ x₂ ↔ a₁ = a₂ ∧ x₁ = x₂ :=
  ⟨fun h ↦ Prod.ext_iff.mp (@mk_injective m n a₁.pos (a₁, x₁) (a₂, x₂) h),
    fun ⟨ha, hx⟩ ↦ by subst ha hx; rfl⟩

/-- The base element $x + 1 \in [n] \subseteq I_n^m$ with root exponent `0`. -/
noncomputable def baseElem {m n : ℕ} (hm : 0 < m) (x : Fin n) : WreathElem m n := mk ⟨0, hm⟩ x

theorem baseElem_def {m n : ℕ} (hm : 0 < m) (x : Fin n) : baseElem hm x = mk ⟨0, hm⟩ x := rfl

@[simp, grind =] theorem val_baseElem {m n : ℕ} (hm : 0 < m) (x : Fin n) :
    ((baseElem hm x : WreathElem m n) : ℂ) = (x.val : ℂ) + 1 := by
  simp [baseElem_def, wreathBaseElem_def]

/-- Decode `z : WreathElem m n` to its unique `(a, x) : Fin m × Fin n`. -/
noncomputable def toPair {m n : ℕ} (z : WreathElem m n) : Fin m × Fin n :=
  Classical.choose (Finset.mem_image.mp z.2)

theorem toPair_def {m n : ℕ} (z : WreathElem m n) :
    toPair z = Classical.choose (Finset.mem_image.mp z.2) := rfl

/-- Evaluating `wreathBaseElem` at `toPair z` recovers `(z : ℂ)`. -/
theorem wreathBaseElem_toPair {m n : ℕ} (z : WreathElem m n) :
    wreathBaseElem m n (toPair z).1 (toPair z).2 = (z : ℂ) :=
  (Classical.choose_spec (Finset.mem_image.mp z.2)).2

/-- The root exponent $a \in \mathrm{Fin}\, m$ of `z = \xi^a(x + 1)`. -/
noncomputable def expOf {m n : ℕ} (z : WreathElem m n) : Fin m := (toPair z).1
/-- The base coordinate $x \in \mathrm{Fin}\, n$ of `z = \xi^a(x + 1)`. -/
noncomputable def coordOf {m n : ℕ} (z : WreathElem m n) : Fin n := (toPair z).2

theorem expOf_def {m n : ℕ} (z : WreathElem m n) : expOf z = (toPair z).1 := rfl
theorem coordOf_def {m n : ℕ} (z : WreathElem m n) : coordOf z = (toPair z).2 := rfl

/-- Evaluating `wreathBaseElem` at `(z.expOf, z.coordOf)` recovers `(z : ℂ)`. -/
theorem wreathBaseElem_expOf_coordOf {m n : ℕ} (z : WreathElem m n) :
    wreathBaseElem m n z.expOf z.coordOf = (z : ℂ) := wreathBaseElem_toPair z

/-- `toPair` is injective on `WreathElem m n`. -/
theorem toPair_injective {m n : ℕ} : Function.Injective (toPair (m := m) (n := n)) :=
  fun _ _ h ↦ ext <| by rw [← wreathBaseElem_toPair _, h, wreathBaseElem_toPair]

@[simp, grind =] theorem toPair_mk {m n : ℕ} (hm : 0 < m) (a : Fin m) (x : Fin n) :
    toPair (mk a x) = (a, x) := wreathBaseElem_injective hm (wreathBaseElem_toPair (mk a x))

@[simp, grind =] theorem expOf_mk {m n : ℕ} (hm : 0 < m) (a : Fin m) (x : Fin n) :
    expOf (mk a x) = a := by rw [expOf_def, toPair_mk hm]

@[simp, grind =] theorem coordOf_mk {m n : ℕ} (hm : 0 < m) (a : Fin m) (x : Fin n) :
    coordOf (mk a x) = x := by rw [coordOf_def, toPair_mk hm]

@[simp, grind =] theorem mk_expOf_coordOf {m n : ℕ} (hm : 0 < m) (z : WreathElem m n) :
    mk z.expOf z.coordOf = z := toPair_injective (by rw [toPair_mk hm]; rfl)

@[simp, grind =] theorem expOf_baseElem {m n : ℕ} (hm : 0 < m) (x : Fin n) :
    (baseElem hm x).expOf = ⟨0, hm⟩ := expOf_mk hm ⟨0, hm⟩ x

@[simp, grind =] theorem coordOf_baseElem {m n : ℕ} (hm : 0 < m) (x : Fin n) :
    (baseElem hm x).coordOf = x := coordOf_mk hm ⟨0, hm⟩ x

@[simp, grind =] theorem norm_val_eq {m n : ℕ} (z : WreathElem m n) :
    ‖(z : ℂ)‖ = (z.coordOf.val : ℝ) + 1 := by
  rw [← wreathBaseElem_expOf_coordOf z, norm_wreathBaseElem]

/-- Canonical equivalence `WreathElem m n ≃ Fin m × Fin n` when `[NeZero m]`. -/
noncomputable def toPairEquiv (m n : ℕ) [NeZero m] : WreathElem m n ≃ Fin m × Fin n where
  toFun := toPair
  invFun p := mk p.1 p.2
  left_inv z := mk_expOf_coordOf (NeZero.pos m) z
  right_inv p := toPair_mk (NeZero.pos m) p.1 p.2

@[simp, grind =] theorem toPairEquiv_apply (m n : ℕ) [NeZero m] (z : WreathElem m n) :
    toPairEquiv m n z = toPair z := rfl
@[simp, grind =] theorem toPairEquiv_symm_apply (m n : ℕ) [NeZero m] (p : Fin m × Fin n) :
    (toPairEquiv m n).symm p = mk p.1 p.2 := rfl

/-- The cardinality of `WreathElem m n` is `m * n` when `[NeZero m]`. -/
theorem card_wreathElem (m n : ℕ) [NeZero m] : Fintype.card (WreathElem m n) = m * n := by
  rw [Fintype.card_congr (toPairEquiv m n), Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Lexicographic order key into `Lex ((Fin m)ᵒᵈ × (Fin n)ᵒᵈ)` implementing
$\xi^{m-1}(n) \prec \dots \prec 1$. -/
noncomputable def ordKey {m n : ℕ} (z : WreathElem m n) : Lex ((Fin m)ᵒᵈ × (Fin n)ᵒᵈ) :=
  toLex (OrderDual.toDual z.expOf, OrderDual.toDual z.coordOf)

theorem ordKey_def {m n : ℕ} (z : WreathElem m n) :
    ordKey z = toLex (OrderDual.toDual z.expOf, OrderDual.toDual z.coordOf) := rfl

/-- `ordKey` is injective on `WreathElem m n`. -/
theorem ordKey_injective {m n : ℕ} : Function.Injective (ordKey (m := m) (n := n)) :=
  fun _ _ h ↦
    let hp := congrArg ofLex h
    toPair_injective (Prod.ext (OrderDual.toDual.injective (congrArg Prod.fst hp))
      (OrderDual.toDual.injective (congrArg Prod.snd hp)))

end WreathElem

/-- Total order $\xi^{m-1}(n) \prec \dots \prec \xi^1(1) \prec n \prec \dots \prec 1$ on
`WreathElem m n`. -/
noncomputable instance instLinearOrderWreathElem (m n : ℕ) : LinearOrder (WreathElem m n) :=
  LinearOrder.lift' WreathElem.ordKey WreathElem.ordKey_injective

namespace WreathElem

/-- Decidable equality on `WreathElem m n` inherited from `instLinearOrderWreathElem`. -/
noncomputable instance instDecidableEq (m n : ℕ) : DecidableEq (WreathElem m n) :=
  LinearOrder.toDecidableEq

/-- Characterization of `<` on `WreathElem m n` in terms of `expOf` and `coordOf`. -/
theorem lt_iff {m n : ℕ} (z₁ z₂ : WreathElem m n) :
    z₁ < z₂ ↔ z₂.expOf < z₁.expOf ∨ (z₁.expOf = z₂.expOf ∧ z₂.coordOf < z₁.coordOf) := by
  change ordKey z₁ < ordKey z₂ ↔ _
  rw [ordKey_def, ordKey_def, Prod.Lex.toLex_lt_toLex]; simp

/-- Characterization of `<` on `WreathElem.mk` when `0 < m`. -/
theorem mk_lt_mk_iff {m n : ℕ} (hm : 0 < m) (a₁ a₂ : Fin m) (x₁ x₂ : Fin n) :
    mk a₁ x₁ < mk a₂ x₂ ↔ a₂ < a₁ ∨ (a₁ = a₂ ∧ x₂ < x₁) := by
  rw [lt_iff, expOf_mk hm, expOf_mk hm, coordOf_mk hm, coordOf_mk hm]

/-- Characterization of `≤` on `WreathElem m n` in terms of `expOf` and `coordOf`. -/
theorem le_iff {m n : ℕ} (z₁ z₂ : WreathElem m n) :
    z₁ ≤ z₂ ↔ z₂.expOf < z₁.expOf ∨ (z₁.expOf = z₂.expOf ∧ z₂.coordOf ≤ z₁.coordOf) := by
  change ordKey z₁ ≤ ordKey z₂ ↔ _
  rw [ordKey_def, ordKey_def, Prod.Lex.toLex_le_toLex]; simp

/-- Characterization of `≤` on `WreathElem.mk` when `0 < m`. -/
theorem mk_le_mk_iff {m n : ℕ} (hm : 0 < m) (a₁ a₂ : Fin m) (x₁ x₂ : Fin n) :
    mk a₁ x₁ ≤ mk a₂ x₂ ↔ a₂ < a₁ ∨ (a₁ = a₂ ∧ x₂ ≤ x₁) := by
  rw [le_iff, expOf_mk hm, expOf_mk hm, coordOf_mk hm, coordOf_mk hm]

/-- The canonical generator $\xi_m = e^{2\pi i / m}$ inside `rootsOfUnity m ℂ`. -/
noncomputable def primRootOfUnity (m : ℕ) [NeZero m] : rootsOfUnity m ℂ :=
  ⟨primRootUnits m,
    (mem_rootsOfUnity m _).mpr (isPrimitiveRoot_primRootUnits (NeZero.ne m)).pow_eq_one⟩

@[simp, grind =] theorem val_primRootOfUnity (m : ℕ) [NeZero m] :
    ((primRootOfUnity m : ℂˣ) : ℂ) = primRootComplex m := rfl

/-- The unique exponent `k : Fin m` of `c : rootsOfUnity m ℂ` with
`primRootUnits m ^ k.val = c`. -/
noncomputable def rootExp {m : ℕ} [NeZero m] (c : rootsOfUnity m ℂ) : Fin m :=
  ⟨Classical.choose ((isPrimitiveRoot_primRootUnits (NeZero.ne m)).eq_pow_of_mem_rootsOfUnity c.2),
    (Classical.choose_spec
      ((isPrimitiveRoot_primRootUnits (NeZero.ne m)).eq_pow_of_mem_rootsOfUnity c.2)).1⟩

theorem primRootUnits_pow_rootExp {m : ℕ} [NeZero m] (c : rootsOfUnity m ℂ) :
    primRootUnits m ^ (rootExp c).val = (c : ℂˣ) :=
  (Classical.choose_spec
    ((isPrimitiveRoot_primRootUnits (NeZero.ne m)).eq_pow_of_mem_rootsOfUnity c.2)).2

@[simp, grind =] theorem primRootComplex_pow_rootExp {m : ℕ} [NeZero m] (c : rootsOfUnity m ℂ) :
    primRootComplex m ^ (rootExp c).val = ((c : ℂˣ) : ℂ) := by
  have h := congrArg Units.val (primRootUnits_pow_rootExp c)
  simpa only [Units.val_pow_eq_pow_val, val_primRootUnits] using h

@[simp, grind =] theorem rootExp_mk_pow {m : ℕ} [NeZero m] (b : Fin m) :
    rootExp (primRootOfUnity m ^ b.val) = b := by
  apply Fin.ext
  have hpow : primRootComplex m ^ (rootExp (primRootOfUnity m ^ b.val)).val =
      primRootComplex m ^ b.val := by
    rw [primRootComplex_pow_rootExp]; simp [primRootOfUnity]
  exact (isPrimitiveRoot_primRootComplex (NeZero.ne m)).pow_inj (rootExp _).isLt b.isLt hpow

/-- Closure of `wreathFinset m n` under multiplication by `rootsOfUnity m ℂ`. -/
theorem mem_wreathFinset_smul {m n : ℕ} [NeZero m] (c : rootsOfUnity m ℂ) (z : WreathElem m n) :
    ((c : ℂˣ) : ℂ) * (z : ℂ) ∈ wreathFinset m n := by
  refine mem_wreathFinset_iff.mpr ⟨rootExp c + z.expOf, z.coordOf, ?_⟩
  have hpow : (primRootUnits m : ℂ) ^ (((rootExp c).val + z.expOf.val) % m) =
      (primRootUnits m : ℂ) ^ ((rootExp c).val + z.expOf.val) := by
    nth_rw 2 [← Nat.div_add_mod ((rootExp c).val + z.expOf.val) m]
    rw [pow_add, pow_mul, val_primRootUnits,
      (isPrimitiveRoot_primRootComplex (NeZero.ne m)).pow_eq_one, one_pow, one_mul]
  rw [wreathBaseElem_def, Fin.val_add, hpow, pow_add]
  nth_rw 1 [val_primRootUnits]
  rw [primRootComplex_pow_rootExp, mul_assoc, ← wreathBaseElem_def, wreathBaseElem_expOf_coordOf]

/-- Multiplicative action of `rootsOfUnity m ℂ` on `WreathElem m n` by complex scaling. -/
noncomputable instance instMulActionRootsOfUnity {m n : ℕ} [NeZero m] :
    MulAction (rootsOfUnity m ℂ) (WreathElem m n) where
  smul c z := ⟨((c : ℂˣ) : ℂ) * (z : ℂ), mem_wreathFinset_smul c z⟩
  one_smul z := ext (by
    change (((1 : rootsOfUnity m ℂ) : ℂˣ) : ℂ) * (z : ℂ) = (z : ℂ)
    simp)
  mul_smul c₁ c₂ z := ext (by
    change (((c₁ * c₂ : rootsOfUnity m ℂ) : ℂˣ) : ℂ) * (z : ℂ) =
      ((c₁ : ℂˣ) : ℂ) * (((c₂ : ℂˣ) : ℂ) * (z : ℂ))
    simp [mul_assoc])

@[simp, grind =] theorem val_smul {m n : ℕ} [NeZero m] (c : rootsOfUnity m ℂ)
    (z : WreathElem m n) : ((c • z : WreathElem m n) : ℂ) = ((c : ℂˣ) : ℂ) * (z : ℂ) := rfl

@[simp, grind =] theorem smul_mk {m n : ℕ} [NeZero m] (c : rootsOfUnity m ℂ) (a : Fin m)
    (x : Fin n) : c • mk a x = mk (rootExp c + a) x := by
  apply ext
  rw [val_smul, val_mk, val_mk, wreathBaseElem_def, wreathBaseElem_def, Fin.val_add]
  have hp : (primRootUnits m : ℂ) ^ (((rootExp c).val + a.val) % m) =
      (primRootUnits m : ℂ) ^ ((rootExp c).val + a.val) := by
    nth_rw 2 [← Nat.div_add_mod ((rootExp c).val + a.val) m]
    rw [pow_add, pow_mul, val_primRootUnits,
      (isPrimitiveRoot_primRootComplex (NeZero.ne m)).pow_eq_one, one_pow, one_mul]
  rw [hp, pow_add, val_primRootUnits, primRootComplex_pow_rootExp, mul_assoc]

@[simp, grind =] theorem coordOf_smul {m n : ℕ} [NeZero m] (c : rootsOfUnity m ℂ)
    (z : WreathElem m n) : (c • z).coordOf = z.coordOf := by
  nth_rw 1 [← mk_expOf_coordOf (NeZero.pos m) z]
  rw [smul_mk, coordOf_mk (NeZero.pos m)]

end WreathElem

end WreathAlphabet

section NormSetAndSlices

/-- The norm projection $|P| = \{\|z\| \mid z \in P\} \subseteq [n]$ of $P \subseteq I_n^m$,
represented as a `Finset (Fin n)` of coordinates. -/
noncomputable def wNormSet {m n : ℕ} (P : Finset (WreathElem m n)) : Finset (Fin n) :=
  P.image WreathElem.coordOf

theorem wNormSet_def {m n : ℕ} (P : Finset (WreathElem m n)) :
    wNormSet P = P.image WreathElem.coordOf := rfl

@[simp, grind =] theorem mem_wNormSet_iff {m n : ℕ} {P : Finset (WreathElem m n)} {x : Fin n} :
    x ∈ wNormSet P ↔ ∃ z ∈ P, z.coordOf = x := by simp [wNormSet_def]

/-- Norm characterization of `wNormSet P`: $x \in |P|$ iff some $z \in P$ has complex norm
$x + 1$. -/
theorem mem_wNormSet_iff_norm {m n : ℕ} (hm : 0 < m) {P : Finset (WreathElem m n)} {x : Fin n} :
    x ∈ wNormSet P ↔ ∃ z ∈ P, ‖(z : ℂ)‖ = (x.val : ℝ) + 1 := by
  rw [mem_wNormSet_iff]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  nth_rw 2 [← WreathElem.mk_expOf_coordOf hm z]
  rw [WreathElem.val_mk, norm_wreathBaseElem]
  exact ⟨fun h ↦ by rw [h], fun h ↦ Fin.ext (by exact_mod_cast add_right_cancel h)⟩

/-- Cardinality of `wNormSet P` is at most `P.card`. -/
theorem card_wNormSet_le {m n : ℕ} (P : Finset (WreathElem m n)) :
    (wNormSet P).card ≤ P.card := Finset.card_image_le

/-- The root-exponent slice $\pi_i(P) = P \cap \xi^i[n]$ for `i : Fin m`. -/
noncomputable def piSlice {m n : ℕ} (i : Fin m) (P : Finset (WreathElem m n)) :
    Finset (WreathElem m n) := P.filter fun z ↦ z.expOf = i

theorem piSlice_def {m n : ℕ} (i : Fin m) (P : Finset (WreathElem m n)) :
    piSlice i P = P.filter fun z ↦ z.expOf = i := rfl

@[simp, grind =] theorem mem_piSlice_iff {m n : ℕ} {i : Fin m} {P : Finset (WreathElem m n)}
    {z : WreathElem m n} : z ∈ piSlice i P ↔ z ∈ P ∧ z.expOf = i := by simp [piSlice_def]

/-- Complex characterization of `piSlice i P`: $z \in \pi_i(P)$ iff $z \in P$ and
$z = \xi_m^i (x + 1)$ for some $x \in \mathrm{Fin}\, n$. -/
theorem mem_piSlice_iff_complex {m n : ℕ} (hm : 0 < m) {i : Fin m}
    {P : Finset (WreathElem m n)} {z : WreathElem m n} :
    z ∈ piSlice i P ↔
      z ∈ P ∧ ∃ x : Fin n, (z : ℂ) = (primRootUnits m : ℂ) ^ i.val * ((x.val : ℂ) + 1) := by
  rw [mem_piSlice_iff]
  refine and_congr_right fun _ ↦ ⟨fun hi ↦ ⟨z.coordOf, ?_⟩, ?_⟩
  · nth_rw 1 [← WreathElem.mk_expOf_coordOf hm z]
    rw [WreathElem.val_mk, wreathBaseElem_def, hi]
  · rintro ⟨x, hx⟩
    have hz : z = WreathElem.mk i x := WreathElem.ext hx
    rw [hz, WreathElem.expOf_mk hm]

/-- Distinct root-exponent slices `piSlice i P` and `piSlice j P` are disjoint. -/
theorem piSlice_disjoint {m n : ℕ} {P : Finset (WreathElem m n)} {i j : Fin m} (hij : i ≠ j) :
    Disjoint (piSlice i P) (piSlice j P) :=
  Finset.disjoint_left.mpr fun _ hzi hzj ↦
    hij ((mem_piSlice_iff.mp hzi).2.symm.trans (mem_piSlice_iff.mp hzj).2)

/-- Disjoint union decomposition $P = \bigsqcup_{i \in \mathrm{Fin}\, m} \pi_i(P)$. -/
@[simp] theorem biUnion_piSlice {m n : ℕ} (P : Finset (WreathElem m n)) :
    Finset.univ.biUnion (fun i : Fin m ↦ piSlice i P) = P := by ext z; simp

/-- Cardinality decomposition $\#P = \sum_{i=0}^{m-1} \#\pi_i(P)$. -/
theorem card_eq_sum_card_piSlice {m n : ℕ} (P : Finset (WreathElem m n)) :
    P.card = ∑ i : Fin m, (piSlice i P).card := by
  nth_rw 1 [← biUnion_piSlice P]
  exact Finset.card_biUnion fun _ _ _ _ hij ↦ piSlice_disjoint hij

/-- Norm projection on a single root-exponent slice preserves cardinality. -/
theorem card_wNormSet_piSlice {m n : ℕ} (i : Fin m) (P : Finset (WreathElem m n)) :
    (wNormSet (piSlice i P)).card = (piSlice i P).card := by
  rw [wNormSet_def, Finset.card_image_of_injOn]
  intro z₁ hz₁ z₂ hz₂ hcoord
  have hm : 0 < m := z₁.expOf.pos
  rw [← WreathElem.mk_expOf_coordOf hm z₁, ← WreathElem.mk_expOf_coordOf hm z₂,
    (mem_piSlice_iff.mp hz₁).2, (mem_piSlice_iff.mp hz₂).2, hcoord]

end NormSetAndSlices

end Papers.arxiv_2510_03580
