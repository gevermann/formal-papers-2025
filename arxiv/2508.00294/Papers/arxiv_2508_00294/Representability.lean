module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arthur Paul Pedersen and Samuel Allen Alexander, "Formal Power Series Representations in
Probability and Expected Utility Theory", arXiv:2508.00294 (v1), https://arxiv.org/abs/2508.00294.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_00294/README.md. -/

public import PaperLib.Algebra.Order.HahnEmbedding

/-!
# Representability (`arxiv-2508.00294`, Section 5)

Section 5 (`sec:Representability`) of Pedersen and Alexander (`arXiv:2508.00294`): the Hahn lexical
function space $\mathbb{R}(\epsilon^\Gamma)$ and ordered field $\mathbb{R}((\epsilon^\Gamma))$,
formal Laurent series (`Lex ℝ⸨X⸩`) and the Levi–Civita subfield of `HahnSeries ℚ ℝ`, index
truncation (`hahnCut`) with the factorial Laurent example, Archimedean relations and selections of
Archimedean representatives (`def:selc`), $\mathbb{Z}$- and $\mathbb{Q}$-spans of shifted
representatives, the Hausner–Wendel/Hahn embedding theorem (`thm:HH`), and Hölder's theorem.

## Main declarations

- `HahnLexicalSpace`, `hahnLexicalEquiv`, `hahnLexical_le_iff`, `algebraMap_hahnLexical_apply`,
  `strictMono_algebraMap_hahnLexical`
- `laurent_support_bddBelow`, `IsLeviCivita`, `leviCivitaSubring`, `leviCivitaSubfield`,
  `laurentToLeviCivita`, `leviCivitaSubfield_lt_top`
- `hahnCut`, `coeff_ofLex_hahnCut`, `factorialLaurentSeries`,
  `hahnCut_three_factorialLaurentSeries`
- `archInfinitesimal`, `archEquiv`, `archInfinitesimal_iff_mk_lt`, `archEquiv_iff_mk_eq`,
  `archClassLe`, `archClassLe_iff_le`, `IsArchimedeanSelection`, `IsPosArchimedeanSelection`,
  `isArchimedeanSelection_iff_isRepSet`, `isPosArchimedeanSelection_iff_isPosRepSet`,
  `exists_isPosArchimedeanSelection`
- `subringSpanSet`, `intSpanNegSub`, `ratSpanNegSub`, `coe_intSpanNegSub_eq_subringSpanSet`,
  `coe_ratSpanNegSub_eq_subringSpanSet`, `ratSpanNegSub_divisible`
- `thm_HH`, `lexHahnSeriesSubsingletonOrderRingIso`, `lexHahnSeriesBotOrderRingIso`,
  `holder_embedding_of_archimedean`

## Source correspondence & errata

`main.tex`.

Source discrepancies (statement discrepancies):
1. In the Levi–Civita example, the sequence representation $\sum_{n=0}^\infty s_{r_n}\epsilon^{r_n}$
   with $(r_n)$ strictly increasing and unbounded characterizes the proper left-finite subfield
   `leviCivitaSubfield` (`IsLeviCivita`), rather than all of `HahnSeries ℚ ℝ`
   (`leviCivitaSubfield < ⊤`).
2. In the Archimedean equivalence definition, the prose writes $u \bowtie v$ where $u \iless v$
   ("infinitesimal relative to" / "infinite relative to") is meant.
3. In Theorem `thm:HH` (HH3), the rational-exponent Hahn field
   $\mathbb{R}((\epsilon^{\mathbb{Q}[\mathfrak{u}-\mathfrak{A}]}))$ is real closed and contains
   the real closure of $\mathbb{R}((\epsilon^{\mathbb{Z}[\mathfrak{u}-\mathfrak{A}]}))$ as its
   relative algebraic closure, rather than being algebraic over
   $\mathbb{R}((\epsilon^{\mathbb{Z}[\mathfrak{u}-\mathfrak{A}]}))$ whenever the value group is
   nontrivial.
4. In Theorem `thm:HH` (HH4), the second summand $w$ in $r\psi(v) + w$ omits $\psi$ and is
   formalized as $r\psi(v) + \psi(w)$. The concluding sentence also repeats
   $\mathbb{Z}[\mathfrak{u}-\mathfrak{A}]$ in the real-closed parenthetical meant for
   $\mathbb{Q}[\mathfrak{u}-\mathfrak{A}]$; both fields are Archimedean complete, while the
   "smallest" minimality claim does not hold when $\mathbb{V}$ has at least three Archimedean
   classes.
-/

@[expose] public section

open scoped HahnSeries LaurentSeries
open PaperLib

namespace Papers.arxiv_2508_00294

/-! ### Hahn lexical function space and ordered field -/

section HahnLexical

/-- The **Hahn lexical function space** $\mathbb{R}(\epsilon^\Gamma)$ over a linearly ordered
set `Γ`, modeled as `Lex (HahnSeries Γ ℝ)`. -/
abbrev HahnLexicalSpace (Γ : Type*) [LinearOrder Γ] := Lex (HahnSeries Γ ℝ)

/-- Every Hahn lexical space over a linearly ordered set `Γ` is an ordered real vector space. -/
scoped instance instIsOrderedModuleHahnLexicalSpace (Γ : Type*) [LinearOrder Γ] :
    IsOrderedModule ℝ (HahnLexicalSpace Γ) where
  smul_le_smul_of_nonneg_left r hr x y hxy := by
    rcases hr.eq_or_lt with rfl | hrpos
    · simp
    · rcases hxy.eq_or_lt with rfl | hlt
      · exact le_rfl
      · refine le_of_lt ((HahnSeries.lt_iff _ _).mpr ?_)
        obtain ⟨i, hj, hi⟩ := (HahnSeries.lt_iff _ _).mp hlt
        exact ⟨i, fun j hji ↦ by simp [hj j hji], mul_lt_mul_of_pos_left hi hrpos⟩
  smul_le_smul_of_nonneg_right x hx r s hrs := by
    rw [← sub_nonneg, ← sub_smul]
    rcases hrs.eq_or_lt with rfl | hlt
    · simp
    · rcases hx.eq_or_lt with rfl | hxpos
      · simp
      · refine le_of_lt ((HahnSeries.lt_iff _ _).mpr ?_)
        obtain ⟨i, hj, hi⟩ := (HahnSeries.lt_iff _ _).mp hxpos
        refine ⟨i, fun j hji ↦ ?_, ?_⟩
        · have hj' : (ofLex x).coeff j = 0 := by simpa using (hj j hji).symm
          simp [ofLex_smul, hj']
        · have hi' : 0 < (ofLex x).coeff i := by simpa using hi
          simp [ofLex_smul, mul_pos (sub_pos.mpr hlt) hi']

/-- Equivalence between `HahnLexicalSpace Γ` and real-valued functions on `Γ` with well-ordered
support. -/
noncomputable def hahnLexicalEquiv (Γ : Type*) [LinearOrder Γ] :
    HahnLexicalSpace Γ ≃ {f : Γ → ℝ // Set.IsWF (Function.support f)} where
  toFun x := ⟨(ofLex x).coeff, (ofLex x).isWF_support⟩
  invFun f := toLex ⟨f.1, f.2.isPWO⟩
  left_inv x := by apply ofLex.injective; ext; rfl
  right_inv f := by ext; rfl

theorem hahnLexicalEquiv_def (Γ : Type*) [LinearOrder Γ] (x : HahnLexicalSpace Γ) :
    (hahnLexicalEquiv Γ x : Γ → ℝ) = (ofLex x).coeff := rfl
@[simp, grind =] theorem hahnLexicalEquiv_apply {Γ : Type*} [LinearOrder Γ]
    (x : HahnLexicalSpace Γ) (γ : Γ) : (hahnLexicalEquiv Γ x : Γ → ℝ) γ = (ofLex x).coeff γ := rfl
@[simp, grind =] theorem hahnLexicalEquiv_symm_apply {Γ : Type*} [LinearOrder Γ]
    (f : {f : Γ → ℝ // Set.IsWF (Function.support f)}) (γ : Γ) :
    (ofLex ((hahnLexicalEquiv Γ).symm f)).coeff γ = f.1 γ := rfl
theorem hahnLexicalEquiv_zero (Γ : Type*) [LinearOrder Γ] :
    ((hahnLexicalEquiv Γ 0 : {f : Γ → ℝ // Set.IsWF (Function.support f)}) : Γ → ℝ) = 0 := rfl
theorem hahnLexicalEquiv_add {Γ : Type*} [LinearOrder Γ] (x y : HahnLexicalSpace Γ) :
    ((hahnLexicalEquiv Γ (x + y) : {f : Γ → ℝ // Set.IsWF (Function.support f)}) : Γ → ℝ) =
      (hahnLexicalEquiv Γ x : Γ → ℝ) + (hahnLexicalEquiv Γ y : Γ → ℝ) := by funext γ; simp
theorem hahnLexicalEquiv_smul {Γ : Type*} [LinearOrder Γ] (r : ℝ) (x : HahnLexicalSpace Γ) :
    ((hahnLexicalEquiv Γ (r • x) : {f : Γ → ℝ // Set.IsWF (Function.support f)}) : Γ → ℝ) =
      r • (hahnLexicalEquiv Γ x : Γ → ℝ) := by funext γ; simp

/-- The difference locus `{γ : Γ | (ofLex f).coeff γ ≠ (ofLex g).coeff γ}` of two Hahn lexical
functions is well-founded. -/
theorem hahnLexical_diff_isWF {Γ : Type*} [LinearOrder Γ] (f g : HahnLexicalSpace Γ) :
    Set.IsWF {γ : Γ | (ofLex f).coeff γ ≠ (ofLex g).coeff γ} := by
  refine ((ofLex f).isWF_support.union (ofLex g).isWF_support).mono fun γ hγ ↦ ?_
  rw [Set.mem_union, HahnSeries.mem_support, HahnSeries.mem_support]
  by_contra hboth; push Not at hboth; exact hγ (hboth.1.trans hboth.2.symm)

/-- Lexicographic order characterization on `HahnLexicalSpace Γ`: `f ≤ g` holds if and only if
`f = g` or `f` is strictly below `g` at the minimum index where their coefficients differ. -/
theorem hahnLexical_le_iff {Γ : Type*} [LinearOrder Γ] {f g : HahnLexicalSpace Γ} :
    f ≤ g ↔
      f = g ∨
        ∃ hne : {γ : Γ | (ofLex f).coeff γ ≠ (ofLex g).coeff γ}.Nonempty,
          (ofLex f).coeff ((hahnLexical_diff_isWF f g).min hne) <
            (ofLex g).coeff ((hahnLexical_diff_isWF f g).min hne) := by
  constructor
  · intro hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact .inl rfl
    · refine .inr ?_
      obtain ⟨i, hj, hi⟩ := (HahnSeries.lt_iff _ _).mp hlt
      have hne : {γ : Γ | (ofLex f).coeff γ ≠ (ofLex g).coeff γ}.Nonempty := ⟨i, hi.ne⟩
      refine ⟨hne, ?_⟩
      set m := (hahnLexical_diff_isWF f g).min hne
      have hm_mem := (hahnLexical_diff_isWF f g).min_mem hne
      rcases ((hahnLexical_diff_isWF f g).min_le hne hi.ne).eq_or_lt with hmi | hmi
      · rw [show m = i from hmi]; exact hi
      · exact (hm_mem (hj m hmi)).elim
  · rintro (rfl | ⟨hne, hlt⟩)
    · exact le_rfl
    · refine le_of_lt ((HahnSeries.lt_iff _ _).mpr ?_)
      refine ⟨(hahnLexical_diff_isWF f g).min hne, fun j hj ↦ ?_, hlt⟩
      by_contra hdiff; exact (hahnLexical_diff_isWF f g).not_lt_min hne hdiff hj

/-- In `Lex ℝ⟦Γ⟧`, monomial comparison `ε^{γ'} ≤ ε^γ` reverses exponent order `γ ≤ γ'`. -/
theorem single_one_le_single_one_iff {Γ : Type*} [LinearOrder Γ] (γ γ' : Γ) :
    toLex (HahnSeries.single γ' (1 : ℝ)) ≤ toLex (HahnSeries.single γ (1 : ℝ)) ↔ γ ≤ γ' := by
  rcases lt_trichotomy γ γ' with hlt | rfl | hgt
  · refine ⟨fun _ ↦ hlt.le, fun _ ↦ le_of_lt ((HahnSeries.lt_iff _ _).mpr ?_)⟩
    refine ⟨γ, fun j hj ↦ ?_, by simp [hlt.ne]⟩
    simp [HahnSeries.coeff_single_of_ne hj.ne, HahnSeries.coeff_single_of_ne (hj.trans hlt).ne]
  · simp
  · refine ⟨fun hle ↦ ?_, fun hle ↦ (hle.not_gt hgt).elim⟩
    have hlt : toLex (HahnSeries.single γ (1 : ℝ)) < toLex (HahnSeries.single γ' (1 : ℝ)) := by
      refine (HahnSeries.lt_iff _ _).mpr ⟨γ', fun j hj ↦ ?_, by simp [hgt.ne]⟩
      simp [HahnSeries.coeff_single_of_ne hj.ne, HahnSeries.coeff_single_of_ne (hj.trans hgt).ne]
    exact (hlt.not_ge hle).elim

section OrderedField

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The canonical real algebra map into `Lex ℝ⟦Γ⟧` sends `r : ℝ` to `toLex (HahnSeries.single 0 r)`.
-/
theorem algebraMap_hahnLexical_apply (r : ℝ) :
    algebraMap ℝ (Lex ℝ⟦Γ⟧) r = toLex (HahnSeries.single (0 : Γ) r) := by
  rw [Lex.algebraMap_right_apply, HahnSeries.algebraMap_apply, HahnSeries.C_apply]; rfl

/-- The canonical real embedding `algebraMap ℝ (Lex ℝ⟦Γ⟧)` is strictly monotone. -/
theorem strictMono_algebraMap_hahnLexical : StrictMono (algebraMap ℝ (Lex ℝ⟦Γ⟧)) := by
  intro r s hrs
  rw [algebraMap_hahnLexical_apply, algebraMap_hahnLexical_apply, HahnSeries.lt_iff]
  refine ⟨0, fun j hj ↦ ?_, by simp [hrs]⟩
  simp [HahnSeries.coeff_single_of_ne hj.ne]

end OrderedField

end HahnLexical

/-! ### Laurent series and the Levi–Civita subfield -/

section LaurentAndLeviCivita

/-- Every formal Laurent series `f : Lex ℝ⸨X⸩` has support bounded below by some `n₀ : ℤ`. -/
theorem laurent_support_bddBelow (f : Lex ℝ⸨X⸩) :
    ∃ n₀ : ℤ, ∀ n ∈ (ofLex f).support, n₀ ≤ n := by
  by_cases hf : ofLex f = 0
  · exact ⟨0, fun n hn ↦ by simp [hf] at hn⟩
  · exact ⟨(ofLex f).order, fun n hn ↦
      HahnSeries.order_le_of_coeff_ne_zero ((HahnSeries.mem_support _ _).mp hn)⟩

/-- A rational Hahn series `f : HahnSeries ℚ ℝ` is **Levi–Civita** if below every rational bound
`q : ℚ` it has only finitely many nonzero coefficients. -/
def IsLeviCivita (f : HahnSeries ℚ ℝ) : Prop :=
  ∀ q : ℚ, {r ∈ f.support | r ≤ q}.Finite

/-- Definitional unfolding of `IsLeviCivita`. -/
theorem isLeviCivita_def (f : HahnSeries ℚ ℝ) :
    IsLeviCivita f = ∀ q : ℚ, {r ∈ f.support | r ≤ q}.Finite := rfl

/-- Characterization of `IsLeviCivita`. -/
@[simp, grind =]
theorem isLeviCivita_iff (f : HahnSeries ℚ ℝ) :
    IsLeviCivita f ↔ ∀ q : ℚ, {r ∈ f.support | r ≤ q}.Finite := Iff.rfl

/-- The product of two Levi–Civita series is Levi–Civita. -/
theorem isLeviCivita_mul {f g : HahnSeries ℚ ℝ} (hf : IsLeviCivita f)
    (hg : IsLeviCivita g) : IsLeviCivita (f * g) := by
  intro q
  by_cases hf0 : f = 0; · simp [hf0]
  by_cases hg0 : g = 0; · simp [hg0]
  refine (((hf (q - g.order)).prod (hg (q - f.order))).image
    (fun p : ℚ × ℚ ↦ p.1 + p.2)).subset fun r hr ↦ ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := HahnSeries.support_mul_subset hr.1
  have ha_ord : f.order ≤ a :=
    HahnSeries.order_le_of_coeff_ne_zero ((HahnSeries.mem_support _ _).mp ha)
  have hb_ord : g.order ≤ b :=
    HahnSeries.order_le_of_coeff_ne_zero ((HahnSeries.mem_support _ _).mp hb)
  exact ⟨(a, b), ⟨⟨ha, by linarith [hr.2]⟩, ⟨hb, by linarith [hr.2]⟩⟩, rfl⟩

/-- The **Levi–Civita subring** of `HahnSeries ℚ ℝ`, consisting of series with finite support
below every rational bound `q : ℚ`. -/
noncomputable def leviCivitaSubring : Subring (HahnSeries ℚ ℝ) where
  carrier := {f | IsLeviCivita f}
  zero_mem' q := by simp
  one_mem' q := (Set.finite_singleton (0 : ℚ)).subset fun _ h ↦ HahnSeries.support_single_subset h.1
  neg_mem' {f} hf q := by simpa using hf q
  add_mem' {f g} hf hg q := ((hf q).union (hg q)).subset fun r hr ↦ by
    rcases HahnSeries.support_add_subset f g hr.1 with h1 | h2
    · exact .inl ⟨h1, hr.2⟩
    · exact .inr ⟨h2, hr.2⟩
  mul_mem' hf hg := isLeviCivita_mul hf hg

/-- The multiplicative inverse of `1 - u` for a strictly positive-order Levi–Civita series `u` is
Levi–Civita. -/
theorem isLeviCivita_inv_one_sub {u : HahnSeries ℚ ℝ} (hu : IsLeviCivita u)
    (hu_ord : 0 < u.orderTop) : IsLeviCivita (1 - u)⁻¹ := by
  by_cases hu0 : u = 0
  · intro q; rw [hu0, sub_zero, inv_one]; exact leviCivitaSubring.one_mem q
  have hu_pos : 0 < u.order := by
    rwa [← HahnSeries.order_eq_orderTop_of_ne_zero hu0, WithTop.coe_pos] at hu_ord
  have h1u_ot : (1 - u).orderTop = 0 := by
    refine le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero ?_) ?_
    · simp [HahnSeries.coeff_eq_zero_of_lt_orderTop hu_ord]
    · rw [sub_eq_add_neg]
      exact (le_min (HahnSeries.zero_le_orderTop_single le_rfl (1 : ℝ))
        (by simpa [HahnSeries.orderTop_neg] using hu_ord.le)).trans
        HahnSeries.min_orderTop_le_orderTop_add
  have h1u_ne : (1 - u) ≠ 0 := HahnSeries.orderTop_ne_top.mp (by simp [h1u_ot])
  have hinv_ot : (1 - u)⁻¹.orderTop = 0 := by
    have hmul := HahnSeries.orderTop_mul (x := 1 - u) (y := (1 - u)⁻¹)
    rw [mul_inv_cancel₀ h1u_ne, HahnSeries.orderTop_one, h1u_ot, zero_add] at hmul
    exact hmul.symm
  have hgeom : ∀ m : ℕ, (1 - u) * ∑ k ∈ Finset.range m, u ^ k = 1 - u ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hpow_ot : ∀ m : ℕ, ((m • u.order : ℚ) : WithTop ℚ) ≤ (u ^ m).orderTop := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ, succ_nsmul, WithTop.coe_add]
      refine (add_le_add ihm ?_).trans HahnSeries.orderTop_add_le_mul
      rw [HahnSeries.order_eq_orderTop_of_ne_zero hu0]
  intro q
  obtain ⟨N, hN⟩ := exists_nat_gt (q / u.order)
  let p : HahnSeries ℚ ℝ := ∑ k ∈ Finset.range N, u ^ k
  have hp_mem : p ∈ leviCivitaSubring :=
    leviCivitaSubring.sum_mem fun k _ ↦ leviCivitaSubring.pow_mem hu k
  have hdiff : (1 - u)⁻¹ - p = (1 - u)⁻¹ * u ^ N := by
    apply mul_left_cancel₀ h1u_ne
    calc (1 - u) * ((1 - u)⁻¹ - p) = (1 - u) * (1 - u)⁻¹ - (1 - u) * p := mul_sub _ _ _
      _ = 1 - (1 - u ^ N) := by rw [mul_inv_cancel₀ h1u_ne, hgeom N]
      _ = (1 - u) * ((1 - u)⁻¹ * u ^ N) := by
        rw [sub_sub_cancel, ← mul_assoc, mul_inv_cancel₀ h1u_ne, one_mul]
  have hdiff_ot : (q : WithTop ℚ) < ((1 - u)⁻¹ - p).orderTop := by
    rw [hdiff]
    have hlt_pow : (q : WithTop ℚ) < ((N • u.order : ℚ) : WithTop ℚ) := by
      rw [WithTop.coe_lt_coe, nsmul_eq_mul]; exact (div_lt_iff₀ hu_pos).mp hN
    refine hlt_pow.trans_le ((hpow_ot N).trans ?_)
    have hmul_le := HahnSeries.orderTop_add_le_mul (x := (1 - u)⁻¹) (y := u ^ N)
    rwa [hinv_ot, zero_add] at hmul_le
  refine (hp_mem q).subset fun r hr ↦ ?_
  have hr_lt : (r : WithTop ℚ) < ((1 - u)⁻¹ - p).orderTop :=
    (WithTop.coe_le_coe.mpr hr.2).trans_lt hdiff_ot
  have hcoeff_eq : (1 - u)⁻¹.coeff r = p.coeff r :=
    sub_eq_zero.mp (by simpa using HahnSeries.coeff_eq_zero_of_lt_orderTop hr_lt)
  have hr_ne : (1 - u)⁻¹.coeff r ≠ 0 := (HahnSeries.mem_support _ _).mp hr.1
  exact ⟨(HahnSeries.mem_support _ _).mpr (hcoeff_eq ▸ hr_ne), hr.2⟩

/-- The multiplicative inverse of a Levi–Civita series is Levi–Civita. -/
theorem isLeviCivita_inv {f : HahnSeries ℚ ℝ} (hf : IsLeviCivita f) : IsLeviCivita f⁻¹ := by
  by_cases hf0 : f = 0; · intro q; simp [hf0]
  let γ₀ : ℚ := f.order
  let c : ℝ := f.leadingCoeff
  have hc : c ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hf0
  let s : HahnSeries ℚ ℝ := HahnSeries.single (-γ₀) c⁻¹
  have hs_lc : IsLeviCivita s := fun q ↦
    (Set.finite_singleton (-γ₀)).subset fun _ h ↦ HahnSeries.support_single_subset h.1
  let u : HahnSeries ℚ ℝ := 1 - s * f
  have hu_lc : IsLeviCivita u :=
    leviCivitaSubring.sub_mem leviCivitaSubring.one_mem (leviCivitaSubring.mul_mem hs_lc hf)
  have hu_ord : 0 < u.orderTop := by
    rw [HahnSeries.zero_lt_orderTop_iff_coeff_eq_zero]
    intro g hg
    rcases hg.lt_or_eq with hlt | rfl
    · have hsf_lt : (s * f).coeff g = 0 := by
        apply HahnSeries.coeff_eq_zero_of_lt_orderTop
        have hord : (s * f).orderTop = 0 := by
          rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single (inv_ne_zero hc),
            ← HahnSeries.order_eq_orderTop_of_ne_zero hf0, ← WithTop.coe_add, neg_add_cancel]
          rfl
        exact hord ▸ WithTop.coe_lt_coe.mpr hlt
      simp [u, hsf_lt, hlt.ne]
    · have hsf_0 : (s * f).coeff 0 = 1 := by
        rw [← add_neg_cancel γ₀]
        change (HahnSeries.single (-γ₀) c⁻¹ * f).coeff (γ₀ + -γ₀) = 1
        rw [HahnSeries.coeff_single_mul_add, ← HahnSeries.leadingCoeff_eq]
        exact inv_mul_cancel₀ hc
      simp [u, hsf_0]
  have hinv_eq : f⁻¹ = (1 - u)⁻¹ * s := by
    have h1u : 1 - u = s * f := by simp [u]
    have hsf_ne : s * f ≠ 0 := mul_ne_zero (HahnSeries.single_ne_zero (inv_ne_zero hc)) hf0
    apply mul_left_cancel₀ hsf_ne
    calc (s * f) * f⁻¹ = s := by rw [mul_assoc, mul_inv_cancel₀ hf0, mul_one]
      _ = (s * f) * ((1 - u)⁻¹ * s) := by
        rw [← mul_assoc, ← h1u, mul_inv_cancel₀ (h1u ▸ hsf_ne), one_mul]
  rw [hinv_eq]
  exact isLeviCivita_mul (isLeviCivita_inv_one_sub hu_lc hu_ord) hs_lc

/-- The **Levi–Civita subfield** of `HahnSeries ℚ ℝ`, consisting of series with finite support
below every rational bound `q : ℚ`. -/
noncomputable def leviCivitaSubfield : Subfield (HahnSeries ℚ ℝ) :=
  { leviCivitaSubring with inv_mem' {f} hf := isLeviCivita_inv (f := f) hf }

/-- Membership criterion for `leviCivitaSubfield`. -/
@[simp, grind =]
theorem mem_leviCivitaSubfield_iff {f : HahnSeries ℚ ℝ} :
    f ∈ leviCivitaSubfield ↔ IsLeviCivita f := Iff.rfl

/-- Every formal Laurent series embeds into `leviCivitaSubfield` under `ramifiedEmbedding ℝ 1`. -/
theorem ramifiedEmbedding_one_mem_leviCivitaSubfield (f : ℝ⸨X⸩) :
    LaurentSeries.ramifiedEmbedding ℝ 1 f ∈ leviCivitaSubfield := by
  rw [mem_leviCivitaSubfield_iff]
  intro q
  obtain ⟨n₀, hn₀⟩ := laurent_support_bddBelow (toLex f)
  have hsub : {r ∈ (LaurentSeries.ramifiedEmbedding ℝ 1 f).support | r ≤ q} ⊆
      (Int.cast : ℤ → ℚ) '' Set.Icc n₀ ⌊q⌋ := by
    intro r ⟨hr_supp, hr_le⟩
    rw [LaurentSeries.support_ramifiedEmbedding] at hr_supp
    obtain ⟨k, hk_supp, rfl⟩ := hr_supp
    simp only [PNat.one_coe, Nat.cast_one, div_one] at hr_le ⊢
    exact ⟨k, ⟨hn₀ k hk_supp, Int.le_floor.mpr hr_le⟩, rfl⟩
  exact ((Set.finite_Icc n₀ ⌊q⌋).image (Int.cast : ℤ → ℚ)).subset hsub

/-- Canonical embedding of the formal Laurent series field `ℝ⸨X⸩` into `leviCivitaSubfield`. -/
noncomputable def laurentToLeviCivita : ℝ⸨X⸩ →+* leviCivitaSubfield :=
  (LaurentSeries.ramifiedEmbedding ℝ 1).toRingHom.codRestrict leviCivitaSubfield.toSubring
    ramifiedEmbedding_one_mem_leviCivitaSubfield

/-- Underlying Hahn series of `laurentToLeviCivita f`. -/
@[simp, grind =]
theorem coe_laurentToLeviCivita (f : ℝ⸨X⸩) :
    (laurentToLeviCivita f : HahnSeries ℚ ℝ) = LaurentSeries.ramifiedEmbedding ℝ 1 f := rfl

/-- `laurentToLeviCivita` is injective. -/
theorem laurentToLeviCivita_injective : Function.Injective laurentToLeviCivita :=
  RingHom.injective laurentToLeviCivita

/-- `laurentToLeviCivita` is strictly monotone for the lexicographic orders. -/
theorem strictMono_laurentToLeviCivita :
    StrictMono (fun f : Lex ℝ⸨X⸩ ↦ toLex (laurentToLeviCivita (ofLex f) : HahnSeries ℚ ℝ)) := by
  intro f g hfg
  have h := TauCeti.puiseuxField.levelEmbedding_strictMono (K := ℝ) 1 hfg
  simpa [TauCeti.puiseuxField.le_iff_toLex_le, TauCeti.puiseuxField.lt_iff_toLex_lt] using h

/-- The strictly increasing rational exponent sequence `n ↦ 1 - 1 / (n + 1)`. -/
theorem strictMono_one_sub_inv_succ :
    StrictMono (fun n : ℕ ↦ (1 : ℚ) - 1 / ((n : ℚ) + 1)) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have h1 : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have h2 : (n : ℚ) + 1 < (n + 1 : ℕ) + 1 := by push_cast; linarith
  linarith [one_div_lt_one_div_of_lt h1 h2]

/-- Explicit witness $\sum_{n=0}^\infty \epsilon^{1 - 1/(n+1)}$ in `HahnSeries ℚ ℝ` outside
`leviCivitaSubfield`. -/
noncomputable def nonLeviCivitaSeries : HahnSeries ℚ ℝ :=
  HahnSeries.embDomain (OrderEmbedding.ofStrictMono _ strictMono_one_sub_inv_succ)
    (HahnSeries.toPowerSeries.symm (PowerSeries.mk fun _ ↦ 1))

/-- `nonLeviCivitaSeries` does not belong to `leviCivitaSubfield`. -/
theorem not_isLeviCivita_nonLeviCivitaSeries : ¬ IsLeviCivita nonLeviCivitaSeries := by
  intro hlc
  let u : ℕ → ℚ := fun n ↦ (1 : ℚ) - 1 / ((n : ℚ) + 1)
  have hsub : Set.range u ⊆ {r ∈ nonLeviCivitaSeries.support | r ≤ 1} := by
    rintro _ ⟨n, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [HahnSeries.mem_support, nonLeviCivitaSeries]
      change (HahnSeries.embDomain (OrderEmbedding.ofStrictMono u strictMono_one_sub_inv_succ)
        (HahnSeries.toPowerSeries.symm (PowerSeries.mk fun _ ↦ 1))).coeff
          (OrderEmbedding.ofStrictMono u strictMono_one_sub_inv_succ n) ≠ 0
      rw [HahnSeries.embDomain_coeff, HahnSeries.coeff_toPowerSeries_symm, PowerSeries.coeff_mk]
      exact one_ne_zero
    · have hpos : (0 : ℚ) < 1 / ((n : ℚ) + 1) := by positivity
      dsimp [u]; linarith
  exact (Set.infinite_range_of_injective strictMono_one_sub_inv_succ.injective)
    ((hlc 1).subset hsub)

/-- The Levi–Civita subfield is strictly contained in `HahnSeries ℚ ℝ`. -/
theorem leviCivitaSubfield_lt_top : leviCivitaSubfield < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun htop ↦ not_isLeviCivita_nonLeviCivitaSeries ?_
  rw [← mem_leviCivitaSubfield_iff, htop]; exact Subfield.mem_top _

end LaurentAndLeviCivita

/-! ### Truncation, Archimedean equivalence, representatives, and spans -/

section TruncationAndArchimedean

/-- The cut (truncation below `ξ`) on `Lex ℝ⟦Γ⟧`, zeroing coefficients at indices `≥ ξ`. -/
noncomputable def hahnCut {Γ : Type*} [LinearOrder Γ] (ξ : Γ) :
    Lex (HahnSeries Γ ℝ) →ₗ[ℝ] Lex (HahnSeries Γ ℝ) :=
  (toLexLinearEquiv ℝ (HahnSeries Γ ℝ)).toLinearMap ∘ₗ
    HahnSeries.truncLTLinearMap ℝ ξ ∘ₗ
    (ofLexLinearEquiv ℝ (HahnSeries Γ ℝ)).toLinearMap

/-- Definitional evaluation of `hahnCut`. -/
theorem hahnCut_def {Γ : Type*} [LinearOrder Γ] (ξ : Γ) (f : Lex (HahnSeries Γ ℝ)) :
    hahnCut ξ f = toLex (HahnSeries.truncLTLinearMap ℝ ξ (ofLex f)) := rfl

/-- Coefficientwise evaluation of `hahnCut`. -/
@[simp, grind =]
theorem coeff_ofLex_hahnCut {Γ : Type*} [LinearOrder Γ] (ξ : Γ) (f : Lex (HahnSeries Γ ℝ))
    (δ : Γ) :
    (ofLex (hahnCut ξ f)).coeff δ = if δ < ξ then (ofLex f).coeff δ else 0 := by
  rw [hahnCut_def, ofLex_toLex, HahnSeries.coe_truncLTLinearMap, HahnSeries.coeff_truncLT]

/-- The factorial Laurent series
$\sum_{n=0}^\infty n! \epsilon^n \in \mathbb{R}((\epsilon^\mathbb{Z}))$. -/
noncomputable def factorialLaurentSeries : Lex ℝ⸨X⸩ :=
  toLex (HahnSeries.ofPowerSeries ℤ ℝ (PowerSeries.mk fun n : ℕ ↦ (Nat.factorial n : ℝ)))

/-- Coefficientwise evaluation of `factorialLaurentSeries` at natural exponents. -/
@[simp, grind =]
theorem coeff_ofLex_factorialLaurentSeries_nat (n : ℕ) :
    (ofLex factorialLaurentSeries).coeff (n : ℤ) = (Nat.factorial n : ℝ) := by
  rw [factorialLaurentSeries, ofLex_toLex, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_mk]

/-- Vanishing of `factorialLaurentSeries` at negative integer exponents. -/
@[simp]
theorem coeff_ofLex_factorialLaurentSeries_neg {k : ℤ} (hk : k < 0) :
    (ofLex factorialLaurentSeries).coeff k = 0 := by
  rw [factorialLaurentSeries, ofLex_toLex, HahnSeries.ofPowerSeries_apply,
    HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, rfl⟩; exact hk.not_ge (Nat.cast_nonneg n)

/-- Truncating $\sum_{n=0}^\infty n! \epsilon^n$ at index `3` gives `1 + ε + 2 ε^2`. -/
theorem hahnCut_three_factorialLaurentSeries :
    hahnCut (3 : ℤ) factorialLaurentSeries =
      1 + toLex (HahnSeries.single (1 : ℤ) (1 : ℝ)) +
        (2 : ℝ) • (toLex (HahnSeries.single (1 : ℤ) (1 : ℝ))) ^ 2 := by
  apply ofLex.injective
  ext k
  rw [coeff_ofLex_hahnCut]
  have hsq : (HahnSeries.single (1 : ℤ) (1 : ℝ)) ^ 2 = HahnSeries.single (2 : ℤ) (1 : ℝ) := by
    rw [sq, HahnSeries.single_mul_single, one_add_one_eq_two, mul_one]
  simp only [ofLex_add, ofLex_one, ofLex_smul, ofLex_pow, ofLex_toLex, HahnSeries.coeff_add,
    HahnSeries.coeff_one, HahnSeries.coeff_smul, smul_eq_mul, hsq]
  rcases lt_or_ge k 0 with hk0 | hk0
  · simp [coeff_ofLex_factorialLaurentSeries_neg hk0, hk0.ne,
      HahnSeries.coeff_single_of_ne (by omega : k ≠ 1),
      HahnSeries.coeff_single_of_ne (by omega : k ≠ 2)]
  · lift k to ℕ using hk0 with m
    rcases lt_or_ge m 3 with hm | hm
    · interval_cases m
      · simpa using coeff_ofLex_factorialLaurentSeries_nat 0
      · simpa using coeff_ofLex_factorialLaurentSeries_nat 1
      · have h2 : (ofLex factorialLaurentSeries).coeff (2 : ℤ) = 2 := by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, coeff_ofLex_factorialLaurentSeries_nat 2]
          norm_num
        simp [h2]
    · simp [show ¬ (m : ℤ) < 3 by omega, show m ≠ 0 by omega,
        HahnSeries.coeff_single_of_ne (by omega : (m : ℤ) ≠ 1),
        HahnSeries.coeff_single_of_ne (by omega : (m : ℤ) ≠ 2)]

section ArchimedeanRelations

variable {V : Type*} [AddCommGroup V] [LinearOrder V]

/-- `u` is **infinitesimal relative to** `v` (`u ≪ v`) when `n • |u| < |v|` for all `n : ℕ`. -/
def archInfinitesimal (u v : V) : Prop := ∀ n : ℕ, n • |u| < |v|

/-- Definitional unfolding of `archInfinitesimal`. -/
theorem archInfinitesimal_def (u v : V) :
    archInfinitesimal u v = ∀ n : ℕ, n • |u| < |v| := rfl

/-- Characterization of `archInfinitesimal`. -/
@[simp, grind =]
theorem archInfinitesimal_iff (u v : V) :
    archInfinitesimal u v ↔ ∀ n : ℕ, n • |u| < |v| := Iff.rfl

/-- `u` and `v` are **Archimedean equivalent** (`u ⋈ v`) when neither is infinitesimal relative to
the other. -/
def archEquiv (u v : V) : Prop := ¬ archInfinitesimal u v ∧ ¬ archInfinitesimal v u

/-- Definitional unfolding of `archEquiv`. -/
theorem archEquiv_def (u v : V) :
    archEquiv u v = (¬ archInfinitesimal u v ∧ ¬ archInfinitesimal v u) := rfl

/-- Characterization of `archEquiv`. -/
@[simp, grind =]
theorem archEquiv_iff (u v : V) :
    archEquiv u v ↔ ¬ archInfinitesimal u v ∧ ¬ archInfinitesimal v u := Iff.rfl

/-- A subset `A : Set V` of nonzero elements is a **selection of Archimedean representatives** if
every nonzero vector is Archimedean equivalent to a unique element of `A`. -/
def IsArchimedeanSelection (A : Set V) : Prop :=
  (∀ u ∈ A, u ≠ 0) ∧
    (∀ u : V, u ≠ 0 → ∃ u' ∈ A, archEquiv u u') ∧
    (∀ u ∈ A, ∀ u' ∈ A, archEquiv u u' → u = u')

/-- Definitional unfolding of `IsArchimedeanSelection`. -/
theorem isArchimedeanSelection_def (A : Set V) :
    IsArchimedeanSelection A =
      ((∀ u ∈ A, u ≠ 0) ∧
        (∀ u : V, u ≠ 0 → ∃ u' ∈ A, archEquiv u u') ∧
        (∀ u ∈ A, ∀ u' ∈ A, archEquiv u u' → u = u')) := rfl

/-- A subset `A : Set V` is a **selection of positive Archimedean representatives** if it is a
selection of Archimedean representatives whose elements are all strictly positive. -/
def IsPosArchimedeanSelection (A : Set V) : Prop :=
  IsArchimedeanSelection A ∧ ∀ v ∈ A, 0 < v

/-- Definitional unfolding of `IsPosArchimedeanSelection`. -/
theorem isPosArchimedeanSelection_def (A : Set V) :
    IsPosArchimedeanSelection A = (IsArchimedeanSelection A ∧ ∀ v ∈ A, 0 < v) := rfl

variable [IsOrderedAddMonoid V]

/-- `archInfinitesimal u v` holds if and only if `ArchimedeanClass.mk v < ArchimedeanClass.mk u`.
-/
theorem archInfinitesimal_iff_mk_lt {u v : V} :
    archInfinitesimal u v ↔ ArchimedeanClass.mk v < ArchimedeanClass.mk u :=
  (ArchimedeanClass.mk_lt_mk).symm

/-- `archEquiv u v` holds if and only if `ArchimedeanClass.mk u = ArchimedeanClass.mk v`. -/
theorem archEquiv_iff_mk_eq {u v : V} :
    archEquiv u v ↔ ArchimedeanClass.mk u = ArchimedeanClass.mk v := by
  rw [archEquiv_def, archInfinitesimal_iff_mk_lt, archInfinitesimal_iff_mk_lt, not_lt, not_lt,
    le_antisymm_iff, and_comm]

/-- `archEquiv` is an equivalence relation on `V`. -/
theorem equivalence_archEquiv : Equivalence (archEquiv (V := V)) where
  refl u := by rw [archEquiv_iff_mk_eq]
  symm h := by simpa [archEquiv_iff_mk_eq] using h.symm
  trans h₁ h₂ := by rw [archEquiv_iff_mk_eq] at h₁ h₂ ⊢; exact h₁.trans h₂

/-- The ordering `U ⊴ W` on `FiniteArchimedeanClass V`: `U = W` or some representative of `W` is
infinitesimal relative to some representative of `U`. -/
def archClassLe (U W : FiniteArchimedeanClass V) : Prop :=
  U = W ∨
    ∃ u : V, ArchimedeanClass.mk u = U.val ∧
      ∃ w : V, ArchimedeanClass.mk w = W.val ∧ archInfinitesimal w u

/-- Definitional unfolding of `archClassLe`. -/
theorem archClassLe_def (U W : FiniteArchimedeanClass V) :
    archClassLe U W =
      (U = W ∨
        ∃ u : V, ArchimedeanClass.mk u = U.val ∧
          ∃ w : V, ArchimedeanClass.mk w = W.val ∧ archInfinitesimal w u) := rfl

/-- `archClassLe U W` coincides with the Mathlib order `U ≤ W` on `FiniteArchimedeanClass V`. -/
@[simp, grind =]
theorem archClassLe_iff_le (U W : FiniteArchimedeanClass V) :
    archClassLe U W ↔ U ≤ W := by
  constructor
  · rintro (rfl | ⟨u, hu, w, hw, hinf⟩)
    · exact le_rfl
    · rw [archInfinitesimal_iff_mk_lt, hu, hw] at hinf
      exact (Subtype.coe_lt_coe.mp hinf).le
  · intro hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact .inl rfl
    · refine .inr ⟨U.val.out, ArchimedeanClass.mk_out U.val, W.val.out,
        ArchimedeanClass.mk_out W.val, ?_⟩
      rw [archInfinitesimal_iff_mk_lt, ArchimedeanClass.mk_out, ArchimedeanClass.mk_out]
      exact Subtype.coe_lt_coe.mpr hlt

/-- Equivalence between `IsArchimedeanSelection A` and `ArchimedeanClass.IsRepSet A`. -/
@[simp, grind =]
theorem isArchimedeanSelection_iff_isRepSet {A : Set V} :
    IsArchimedeanSelection A ↔ ArchimedeanClass.IsRepSet A := by
  rw [ArchimedeanClass.isRepSet_def, isArchimedeanSelection_def]
  constructor
  · rintro ⟨h0, har1, har2⟩
    refine ⟨h0, fun c ↦ ?_⟩
    have hc_out : c.val.out ≠ 0 := by
      intro hz; have hmk := ArchimedeanClass.mk_out c.val
      rw [hz, ArchimedeanClass.mk_zero] at hmk; exact c.2 hmk.symm
    obtain ⟨u', hu'A, heq⟩ := har1 c.val.out hc_out
    rw [archEquiv_iff_mk_eq, ArchimedeanClass.mk_out] at heq
    refine ⟨u', ⟨hu'A, heq.symm⟩, fun v ⟨hvA, hvmk⟩ ↦ har2 v hvA u' hu'A ?_⟩
    rw [archEquiv_iff_mk_eq, hvmk, heq]
  · rintro ⟨h0, hrep⟩
    refine ⟨h0, fun u hu ↦ ?_, fun u hu u' hu' heq ↦ ?_⟩
    · obtain ⟨u', ⟨hu'A, hmk⟩, -⟩ := hrep (FiniteArchimedeanClass.mk u hu)
      exact ⟨u', hu'A, by rw [archEquiv_iff_mk_eq, hmk, FiniteArchimedeanClass.val_mk]⟩
    · exact (hrep (FiniteArchimedeanClass.mk u (h0 u hu))).unique ⟨hu, rfl⟩
        ⟨hu', (archEquiv_iff_mk_eq.mp heq).symm⟩

/-- Equivalence between `IsPosArchimedeanSelection A` and `ArchimedeanClass.IsPosRepSet A`. -/
@[simp, grind =]
theorem isPosArchimedeanSelection_iff_isPosRepSet {A : Set V} :
    IsPosArchimedeanSelection A ↔ ArchimedeanClass.IsPosRepSet A := by
  rw [isPosArchimedeanSelection_def, ArchimedeanClass.isPosRepSet_def,
    isArchimedeanSelection_iff_isRepSet]

/-- Extract `ArchimedeanClass.IsPosRepSet A` from `IsPosArchimedeanSelection A`. -/
theorem IsPosArchimedeanSelection.isPosRepSet {A : Set V} (hA : IsPosArchimedeanSelection A) :
    ArchimedeanClass.IsPosRepSet A :=
  isPosArchimedeanSelection_iff_isPosRepSet.mp hA

end ArchimedeanRelations

/-- Every linearly ordered abelian group admits a selection of positive Archimedean representatives.
-/
theorem exists_isPosArchimedeanSelection (V : Type*) [AddCommGroup V] [LinearOrder V]
    [IsOrderedAddMonoid V] : ∃ A : Set V, IsPosArchimedeanSelection A := by
  obtain ⟨A, hA⟩ := ArchimedeanClass.exists_isPosRepSet V
  exact ⟨A, isPosArchimedeanSelection_iff_isPosRepSet.mpr hA⟩

section Spans

variable {V : Type*} [AddCommGroup V]

/-- For a subring `S` of `ℝ` and subset `U` of an `ℝ`-vector space `V`, the `S`-span `S[U]`
consisting of nonempty finite `S`-linear combinations of elements of `U`. -/
def subringSpanSet [Module ℝ V] (S : Subring ℝ) (U : Set V) : Set V :=
  {v : V | ∃ (n : ℕ) (_ : 0 < n) (s : Fin n → S) (w : Fin n → U),
    v = ∑ i : Fin n, (s i : ℝ) • (w i : V)}

/-- Definitional unfolding of `subringSpanSet`. -/
theorem subringSpanSet_def [Module ℝ V] (S : Subring ℝ) (U : Set V) :
    subringSpanSet S U =
      {v : V | ∃ (n : ℕ) (_ : 0 < n) (s : Fin n → S) (w : Fin n → U),
        v = ∑ i : Fin n, (s i : ℝ) • (w i : V)} := rfl

/-- Membership characterization for `subringSpanSet`. -/
@[simp, grind =]
theorem mem_subringSpanSet_iff [Module ℝ V] (S : Subring ℝ) (U : Set V) (v : V) :
    v ∈ subringSpanSet S U ↔
      ∃ (n : ℕ) (_ : 0 < n) (s : Fin n → S) (w : Fin n → U),
        v = ∑ i : Fin n, (s i : ℝ) • (w i : V) := Iff.rfl

/-- The additive subgroup `ℤ[u - A]` generated by `{u - v | v ∈ A}`. -/
def intSpanNegSub (A : Set V) (u : V) : AddSubgroup V :=
  AddSubgroup.closure ((fun v ↦ u - v) '' A)

/-- Definitional unfolding of `intSpanNegSub`. -/
theorem intSpanNegSub_def (A : Set V) (u : V) :
    intSpanNegSub A u = AddSubgroup.closure ((fun v ↦ u - v) '' A) := rfl

/-- The `ℚ`-submodule `ℚ[u - A]` spanned by `{u - v | v ∈ A}` inside an `ℝ`-vector space `V`. -/
noncomputable def ratSpanNegSub [Module ℝ V] (A : Set V) (u : V) :
    @Submodule ℚ V _ _ (Module.compHom V (algebraMap ℚ ℝ)) :=
  let _ : Module ℚ V := Module.compHom V (algebraMap ℚ ℝ)
  Submodule.span ℚ ((fun v ↦ u - v) '' A)

/-- Underlying set characterization of `ratSpanNegSub` when `V` carries an ambient `Module ℚ V`.
-/
theorem coe_ratSpanNegSub_eq_span [Module ℝ V] [instQ : Module ℚ V] (A : Set V) (u : V) :
    (ratSpanNegSub A u : Set V) = Submodule.span ℚ ((fun v ↦ u - v) '' A) := by
  have heq : instQ = Module.compHom V (algebraMap ℚ ℝ) := Subsingleton.elim _ _
  cases heq; rfl

private lemma subringSpanSet_zero_mem [Module ℝ V] {S : Subring ℝ} {U : Set V}
    (h0U : (0 : V) ∈ U) : (0 : V) ∈ subringSpanSet S U :=
  ⟨1, Nat.one_pos, fun _ ↦ 0, fun _ ↦ ⟨0, h0U⟩, by simp⟩

private lemma subringSpanSet_add_mem [Module ℝ V] {S : Subring ℝ} {U : Set V} {x y : V}
    (hx : x ∈ subringSpanSet S U) (hy : y ∈ subringSpanSet S U) :
    x + y ∈ subringSpanSet S U := by
  rcases hx with ⟨n, hn, sx, wx, rfl⟩; rcases hy with ⟨m, hm, sy, wy, rfl⟩
  refine ⟨n + m, Nat.add_pos_left hn m, Fin.addCases sx sy, Fin.addCases wx wy, ?_⟩
  rw [Fin.sum_univ_add]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp

/-- When `u ∈ A`, the carrier of `intSpanNegSub A u` coincides with `subringSpanSet` for the
subring of integers in `ℝ`. -/
theorem coe_intSpanNegSub_eq_subringSpanSet [Module ℝ V] {A : Set V} {u : V} (hu : u ∈ A) :
    (intSpanNegSub A u : Set V) =
      subringSpanSet (Int.castRingHom ℝ).range ((fun v ↦ u - v) '' A) := by
  let U : Set V := (fun v ↦ u - v) '' A
  have h0U : (0 : V) ∈ U := ⟨u, hu, sub_self u⟩
  have hsub_add : (intSpanNegSub A u : Set V) ⊆ subringSpanSet (Int.castRingHom ℝ).range U := by
    let H : AddSubgroup V :=
      { carrier := subringSpanSet (Int.castRingHom ℝ).range U
        zero_mem' := subringSpanSet_zero_mem h0U
        add_mem' := subringSpanSet_add_mem
        neg_mem' := fun ⟨n, hn, sx, wx, hx⟩ ↦
          ⟨n, hn, fun i ↦ -sx i, wx, by simp [hx, Finset.sum_neg_distrib]⟩ }
    change (AddSubgroup.closure U : Set V) ⊆ (H : Set V)
    rw [SetLike.coe_subset_coe, AddSubgroup.closure_le]
    exact fun x hx ↦ ⟨1, Nat.one_pos, fun _ ↦ 1, fun _ ↦ ⟨x, hx⟩, by simp⟩
  refine Set.Subset.antisymm hsub_add ?_
  rintro x ⟨n, _, s, w, rfl⟩
  refine AddSubgroup.sum_mem _ fun i _ ↦ ?_
  obtain ⟨k, hk⟩ := (s i).2; rw [← hk]
  change ((k : ℤ) : ℝ) • (w i : V) ∈ intSpanNegSub A u
  rw [Int.cast_smul_eq_zsmul ℝ k (w i : V)]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (w i).2) k

/-- When `u ∈ A`, the carrier of `ratSpanNegSub A u` coincides with `subringSpanSet` for the
subring of rationals in `ℝ`. -/
theorem coe_ratSpanNegSub_eq_subringSpanSet [Module ℝ V] {A : Set V} {u : V} (hu : u ∈ A) :
    (ratSpanNegSub A u : Set V) =
      subringSpanSet (Rat.castHom ℝ).range ((fun v ↦ u - v) '' A) := by
  let _ : Module ℚ V := Module.compHom V (algebraMap ℚ ℝ)
  let U : Set V := (fun v ↦ u - v) '' A
  have h0U : (0 : V) ∈ U := ⟨u, hu, sub_self u⟩
  have hsub_add : (ratSpanNegSub A u : Set V) ⊆ subringSpanSet (Rat.castHom ℝ).range U := by
    let M : Submodule ℚ V :=
      { carrier := subringSpanSet (Rat.castHom ℝ).range U
        zero_mem' := subringSpanSet_zero_mem h0U
        add_mem' := subringSpanSet_add_mem
        smul_mem' := by
          rintro q x ⟨n, hn, sx, wx, rfl⟩
          refine ⟨n, hn, fun i ↦ ⟨(q : ℝ), ⟨q, rfl⟩⟩ * sx i, wx, ?_⟩
          have hqsmul : q • ∑ i : Fin n, (sx i : ℝ) • (wx i : V) =
              (q : ℝ) • ∑ i : Fin n, (sx i : ℝ) • (wx i : V) := rfl
          rw [hqsmul, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_smul] }
    change (Submodule.span ℚ U : Set V) ⊆ (M : Set V)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    exact fun x hx ↦ ⟨1, Nat.one_pos, fun _ ↦ 1, fun _ ↦ ⟨x, hx⟩, by simp⟩
  refine Set.Subset.antisymm hsub_add ?_
  rintro x ⟨n, _, s, w, rfl⟩
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain ⟨q, hq⟩ := (s i).2; rw [← hq]
  have hqsmul : (q : ℝ) • (w i : V) = q • (w i : V) := rfl
  change (q : ℝ) • (w i : V) ∈ ratSpanNegSub A u
  rw [hqsmul]; exact Submodule.smul_mem _ q (Submodule.subset_span (w i).2)

/-- `intSpanNegSub A u` is contained in the underlying additive subgroup of `ratSpanNegSub A u`. -/
theorem intSpanNegSub_le_ratSpanNegSub [Module ℝ V] (A : Set V) (u : V) :
    intSpanNegSub A u ≤ (ratSpanNegSub A u).toAddSubgroup := by
  let _ : Module ℚ V := Module.compHom V (algebraMap ℚ ℝ)
  rw [intSpanNegSub_def, AddSubgroup.closure_le]
  exact Submodule.subset_span

/-- `ratSpanNegSub A u` is divisible by every positive natural number. -/
theorem ratSpanNegSub_divisible [Module ℝ V] (A : Set V) (u : V)
    (g : ratSpanNegSub A u) (n : ℕ) (hn : 0 < n) :
    ∃ d : ratSpanNegSub A u, n • d = g := by
  let _ : Module ℚ V := Module.compHom V (algebraMap ℚ ℝ)
  refine ⟨(n : ℚ)⁻¹ • g, Subtype.ext ?_⟩
  rw [AddSubmonoidClass.coe_nsmul]
  have hcoe : (((n : ℚ)⁻¹ • g : ratSpanNegSub A u) : V) =
      (algebraMap ℚ ℝ (n : ℚ)⁻¹) • g.1 := rfl
  rw [hcoe, map_inv₀, map_natCast, ← Nat.cast_smul_eq_nsmul ℝ n, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]

end Spans

end TruncationAndArchimedean

/-! ### Hahn–Hausner–Wendel representation theorem and Hölder's theorem -/

section MainTheoremAndHolder

section AlgebraExtension

variable {V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] [Module ℝ V]

/-- Inclusion `intSpanNegSub A u →+ ratSpanNegSub A u` as an additive monoid homomorphism. -/
def intSpanToRatSpanAddMonoidHom (A : Set V) (u : V) :
    intSpanNegSub A u →+ ratSpanNegSub A u where
  toFun x := ⟨x.1, intSpanNegSub_le_ratSpanNegSub A u x.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Canonical `Lex ℝ⟦intSpanNegSub A u⟧`-algebra structure on `Lex ℝ⟦ratSpanNegSub A u⟧`. -/
noncomputable scoped instance (priority := 1100) instAlgebraLexIntSpanRatSpan
    (A : Set V) (u : V) :
    Algebra (Lex ℝ⟦intSpanNegSub A u⟧) (Lex ℝ⟦ratSpanNegSub A u⟧) :=
  let emb : ℝ⟦intSpanNegSub A u⟧ →+* ℝ⟦ratSpanNegSub A u⟧ :=
    HahnSeries.embDomainRingHom (intSpanToRatSpanAddMonoidHom A u)
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)) (fun _ _ ↦ Iff.rfl)
  RingHom.toAlgebra
    { toFun x := toLex (emb (ofLex x))
      map_one' := by apply_fun ofLex; simp [emb]
      map_mul' _ _ := by apply_fun ofLex; simp [emb]
      map_zero' := by apply_fun ofLex; simp [emb]
      map_add' _ _ := by apply_fun ofLex; simp [emb] }

/-- The canonical embedding `Lex ℝ⟦intSpanNegSub A u⟧ →+* Lex ℝ⟦ratSpanNegSub A u⟧` is strictly
monotone. -/
theorem strictMono_algebraMap_lexIntSpanRatSpan (A : Set V) (u : V) :
    StrictMono (algebraMap (Lex ℝ⟦intSpanNegSub A u⟧) (Lex ℝ⟦ratSpanNegSub A u⟧)) := by
  let ι : intSpanNegSub A u ↪o ratSpanNegSub A u :=
    ⟨⟨intSpanToRatSpanAddMonoidHom A u, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩
  exact (HahnSeries.embDomainOrderEmbedding (R := ℝ) ι).strictMono

/-- The rational-span Hahn lexical field `Lex ℝ⟦ratSpanNegSub A u⟧` is real closed. -/
theorem isRealClosed_lexRatSpanNegSub (A : Set V) (u : V) :
    IsRealClosed (Lex ℝ⟦ratSpanNegSub A u⟧) := by
  have : IsRealClosed ℝ⟦ratSpanNegSub A u⟧ :=
    HahnSeries.isRealClosed_of_divisible (ratSpanNegSub_divisible A u)
  exact Lex.instIsRealClosed

/-- Canonical `Lex ℝ⟦intSpanNegSub A u⟧`-algebra structure on the relative algebraic closure
inside `Lex ℝ⟦ratSpanNegSub A u⟧`. -/
noncomputable scoped instance (priority := 1100) instAlgebraLexIntSpanAlgebraicClosure
    (A : Set V) (u : V) :
    Algebra (Lex ℝ⟦intSpanNegSub A u⟧)
      (algebraicClosure (Lex ℝ⟦intSpanNegSub A u⟧) (Lex ℝ⟦ratSpanNegSub A u⟧)) :=
  Subalgebra.algebra
    (algebraicClosure (Lex ℝ⟦intSpanNegSub A u⟧) (Lex ℝ⟦ratSpanNegSub A u⟧)).toSubalgebra

/-- The relative algebraic closure of `Lex ℝ⟦intSpanNegSub A u⟧` inside
`Lex ℝ⟦ratSpanNegSub A u⟧` is a real closure of `Lex ℝ⟦intSpanNegSub A u⟧`. -/
theorem isRealClosure_algebraicClosure_lexIntSpanRatSpan (A : Set V) (u : V) :
    IsRealClosure (Lex ℝ⟦intSpanNegSub A u⟧)
      (algebraicClosure (Lex ℝ⟦intSpanNegSub A u⟧) (Lex ℝ⟦ratSpanNegSub A u⟧)) := by
  have := isRealClosed_lexRatSpanNegSub A u
  refine algebraicClosure.isRealClosure fun x hx ↦ ?_
  apply IsSquare.of_nonneg
  rw [← map_zero (algebraMap (Lex ℝ⟦intSpanNegSub A u⟧) (Lex ℝ⟦ratSpanNegSub A u⟧))]
  exact (strictMono_algebraMap_lexIntSpanRatSpan A u).monotone hx

end AlgebraExtension

/-- **Hahn–Hausner–Wendel representation theorem**: given a linearly ordered real
vector space `V`, a selection `A` of positive Archimedean representatives, and `u ∈ A`, there is a
strictly monotone `ℝ`-linear map `ψ : V →ₗ[ℝ] Lex ℝ⟦intSpanNegSub A u⟧` sending each `v ∈ A` to
the unit monomial `ε^{u - v}` (in particular `ψ u = 1`), closed under all cuts `hahnCut γ`, and
such that `Lex ℝ⟦ratSpanNegSub A u⟧` is real closed, its relative algebraic closure over
`Lex ℝ⟦intSpanNegSub A u⟧` is a real closure, `ψ` is linear and order-preserving, and both Hahn
fields are Archimedean complete. -/
theorem thm_HH {V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]
    [Module ℝ V] [IsOrderedModule ℝ V] {A : Set V}
    (hA : IsPosArchimedeanSelection A) {u : V} (hu : u ∈ A) :
    ∃ ψ : V →ₗ[ℝ] Lex ℝ⟦intSpanNegSub A u⟧,
      (∀ v (hv : v ∈ A),
        ψ v = toLex (HahnSeries.single ⟨u - v, AddSubgroup.subset_closure ⟨v, hv, rfl⟩⟩ 1)) ∧
      ψ u = 1 ∧
      (∀ (x : V) (γ : intSpanNegSub A u), hahnCut γ (ψ x) ∈ LinearMap.range ψ) ∧
      (IsRealClosed (Lex ℝ⟦ratSpanNegSub A u⟧) ∧
        IsRealClosure (Lex ℝ⟦intSpanNegSub A u⟧)
          (algebraicClosure (Lex ℝ⟦intSpanNegSub A u⟧) (Lex ℝ⟦ratSpanNegSub A u⟧))) ∧
      (∀ (r : ℝ) (v w : V), ψ (r • v + w) = r • ψ v + ψ w) ∧
      (∀ v w : V, v ≤ w ↔ ψ v ≤ ψ w) ∧
      (Field.IsArchimedeanComplete (Lex ℝ⟦intSpanNegSub A u⟧) ∧
        Field.IsArchimedeanComplete (Lex ℝ⟦ratSpanNegSub A u⟧)) := by
  let hAp := hA.isPosRepSet
  let ι : FiniteArchimedeanClass V ↪o intSpanNegSub A u :=
    { toFun c := ⟨u - hAp.isRepSet.rep c,
        AddSubgroup.subset_closure ⟨hAp.isRepSet.rep c, hAp.isRepSet.rep_mem c, rfl⟩⟩
      inj' _ _ h := (hAp.negSubOrderEmbedding u).injective (congrArg Subtype.val h)
      map_rel_iff' := (hAp.negSubOrderEmbedding u).map_rel_iff }
  obtain ⟨ψ, hψ_mono, hψ_single, hψ_trunc⟩ :=
    LinearMap.exists_hahnEmbedding_of_orderEmbedding hAp ι
  refine ⟨ψ, ?_, ?_, hψ_trunc, ⟨isRealClosed_lexRatSpanNegSub A u,
      isRealClosure_algebraicClosure_lexIntSpanRatSpan A u⟩,
    fun r v w ↦ by rw [map_add, map_smul], fun v w ↦ hψ_mono.le_iff_le.symm,
    ⟨HahnSeries.isArchimedeanComplete_lex _, HahnSeries.isArchimedeanComplete_lex _⟩⟩
  · intro v hv
    have hv0 : v ≠ 0 := hAp.isRepSet.ne_zero hv
    have hι : ι (FiniteArchimedeanClass.mk v hv0) =
        ⟨u - v, AddSubgroup.subset_closure ⟨v, hv, rfl⟩⟩ := Subtype.ext <| by
      change u - hAp.isRepSet.rep (FiniteArchimedeanClass.mk v hv0) = u - v
      rw [hAp.isRepSet.rep_finiteArchimedeanClassMk hv]
    simpa [hι] using hψ_single v hv hv0
  · have hu0 : u ≠ 0 := hAp.isRepSet.ne_zero hu
    have hι : ι (FiniteArchimedeanClass.mk u hu0) = 0 := Subtype.ext <| by
      change u - hAp.isRepSet.rep (FiniteArchimedeanClass.mk u hu0) = 0
      rw [hAp.isRepSet.rep_finiteArchimedeanClassMk hu, sub_self]
    simpa [hι] using hψ_single u hu hu0

/-- When `Γ` is a `Subsingleton` ordered abelian group (`Γ = {0}`), `Lex ℝ⟦Γ⟧` is canonically
order-ring isomorphic to `ℝ`. -/
noncomputable def lexHahnSeriesSubsingletonOrderRingIso (Γ : Type*) [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Subsingleton Γ] : Lex ℝ⟦Γ⟧ ≃+*o ℝ where
  toFun x := (ofLex x).coeff 0
  invFun r := toLex (HahnSeries.single (0 : Γ) r)
  left_inv x := ofLex.injective <| by
    ext γ; rw [Subsingleton.elim γ 0, ofLex_toLex, HahnSeries.coeff_single_same]
  right_inv r := by simp
  map_mul' x y := by
    have hx : ofLex x = HahnSeries.single (0 : Γ) ((ofLex x).coeff 0) := by
      ext γ; rw [Subsingleton.elim γ 0, HahnSeries.coeff_single_same]
    have hy : ofLex y = HahnSeries.single (0 : Γ) ((ofLex y).coeff 0) := by
      ext γ; rw [Subsingleton.elim γ 0, HahnSeries.coeff_single_same]
    conv_lhs => rw [ofLex_mul, hx, hy, HahnSeries.single_mul_single, add_zero,
      HahnSeries.coeff_single_same]
  map_add' x y := by simp
  map_le_map_iff' {x y} := by
    constructor
    · intro hle
      rcases hle.eq_or_lt with heq | hlt
      · exact le_of_eq (ofLex.injective <| by ext γ; rw [Subsingleton.elim γ 0, heq])
      · refine le_of_lt ((HahnSeries.lt_iff _ _).mpr ⟨0, fun j hj ↦ ?_, hlt⟩)
        exact (hj.ne (Subsingleton.elim j 0)).elim
    · intro hle
      rcases hle.eq_or_lt with rfl | hlt
      · exact le_rfl
      · obtain ⟨i, _, hi⟩ := (HahnSeries.lt_iff _ _).mp hlt
        rw [Subsingleton.elim i 0] at hi; exact hi.le

/-- Evaluation of `lexHahnSeriesSubsingletonOrderRingIso`. -/
@[simp, grind =] theorem lexHahnSeriesSubsingletonOrderRingIso_apply (Γ : Type*) [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Subsingleton Γ] (x : Lex ℝ⟦Γ⟧) :
    lexHahnSeriesSubsingletonOrderRingIso Γ x = (ofLex x).coeff 0 := rfl

/-- Inverse evaluation of `lexHahnSeriesSubsingletonOrderRingIso`. -/
@[simp, grind =] theorem lexHahnSeriesSubsingletonOrderRingIso_symm_apply (Γ : Type*)
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Subsingleton Γ] (r : ℝ) :
    (lexHahnSeriesSubsingletonOrderRingIso Γ).symm r = toLex (HahnSeries.single (0 : Γ) r) := rfl

/-- Canonical ordered ring isomorphism `Lex ℝ⟦(⊥ : AddSubgroup V)⟧ ≃+*o ℝ`. -/
noncomputable def lexHahnSeriesBotOrderRingIso (V : Type*) [AddCommGroup V] [LinearOrder V]
    [IsOrderedAddMonoid V] : Lex ℝ⟦(⊥ : AddSubgroup V)⟧ ≃+*o ℝ :=
  lexHahnSeriesSubsingletonOrderRingIso (⊥ : AddSubgroup V)

/-- For a singleton selection `{u}`, `intSpanNegSub {u} u = ⊥`. -/
theorem intSpanNegSub_singleton_eq_bot {V : Type*} [AddCommGroup V] (u : V) :
    intSpanNegSub ({u} : Set V) u = ⊥ := by
  rw [intSpanNegSub_def]
  have himg : ((fun v ↦ u - v) '' ({u} : Set V)) = {(0 : V)} := by ext x; simp
  rw [himg, AddSubgroup.closure_singleton_zero]

private lemma strictMono_of_le_iff_le {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : ∀ x y, x ≤ y ↔ f x ≤ f y) : StrictMono f :=
  fun _ _ h ↦ lt_iff_le_not_ge.mpr ⟨(hf _ _).mp h.le, fun hge ↦ h.not_ge ((hf _ _).mpr hge)⟩

/-- **Hölder's Theorem** as the `Archimedean V` (`Γ = {0}`) corollary of `thm_HH`: every
nontrivial Archimedean linearly ordered `ℝ`-vector space `V` is order-linearly isomorphic to `ℝ`.
-/
theorem holder_embedding_of_archimedean (V : Type*) [AddCommGroup V] [LinearOrder V]
    [IsOrderedAddMonoid V] [Module ℝ V] [IsOrderedModule ℝ V] [Nontrivial V] [Archimedean V] :
    ∃ e : V ≃ₗ[ℝ] ℝ, StrictMono e := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let u : V := |v|
  have hu : 0 < u := abs_pos.mpr hv
  have hA : IsPosArchimedeanSelection ({u} : Set V) := by
    rw [isPosArchimedeanSelection_def, isArchimedeanSelection_def]
    refine ⟨⟨fun _ h ↦ by subst h; exact hu.ne', fun w hw ↦ ⟨u, Set.mem_singleton u, ?_⟩,
      fun _ hx _ hy _ ↦ by subst hx hy; rfl⟩, fun _ h ↦ by subst h; exact hu⟩
    rw [archEquiv_iff_mk_eq]
    exact ArchimedeanClass.mk_eq_mk_of_archimedean hw hu.ne'
  obtain ⟨ψ, -, hψu, -, -, -, hψ_ord, -⟩ := thm_HH hA (Set.mem_singleton u)
  have hbot : intSpanNegSub ({u} : Set V) u = ⊥ := intSpanNegSub_singleton_eq_bot u
  have : Subsingleton (intSpanNegSub ({u} : Set V) u) := ⟨fun a b ↦ Subtype.ext <| by
    have ha : a.1 = 0 := by simpa [hbot] using a.2
    have hb : b.1 = 0 := by simpa [hbot] using b.2
    exact ha.trans hb.symm⟩
  let eBot := lexHahnSeriesSubsingletonOrderRingIso (intSpanNegSub ({u} : Set V) u)
  let φ : V →ₗ[ℝ] ℝ :=
    { toFun x := eBot (ψ x)
      map_add' x y := by rw [map_add, map_add]
      map_smul' r x := by rw [map_smul]; simp [eBot] }
  have hφ_strict : StrictMono φ := (strictMono_of_le_iff_le fun _ _ ↦
    (map_le_map_iff eBot).symm).comp (strictMono_of_le_iff_le hψ_ord)
  have hφu : φ u = 1 := by simp [φ, hψu]
  exact ⟨LinearEquiv.ofBijective φ ⟨hφ_strict.injective, fun r ↦ ⟨r • u, by simp [φ, hφu]⟩⟩,
    hφ_strict⟩

end MainTheoremAndHolder

end Papers.arxiv_2508_00294
