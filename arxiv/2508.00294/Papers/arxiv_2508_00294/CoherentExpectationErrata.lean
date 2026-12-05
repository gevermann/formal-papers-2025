module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arthur Paul Pedersen and Samuel Allen Alexander, "Formal Power Series Representations in
Probability and Expected Utility Theory", arXiv:2508.00294 (v1), https://arxiv.org/abs/2508.00294.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_00294/README.md. -/

public import Papers.arxiv_2508_00294.CoherentExpectation

/-!
# Counterexamples for Statement Refinements in Theorem 1 & Example 3 (`arxiv-2508.00294`)

Compiling counterexamples witnessing the sharpness of the hypothesis refinements in
`CoherentExpectation.lean` for Theorem 1 (`\label{bbEtheorem}`, lines 432–447) and Example 3
(`\label{coherencyexample}`, lines 537–541):

## Main declarations

- `not_bbEtheorem_cs2_without_gambleLe_mono`: on `Ω = Bool` and `L = ⊤`, the non-Archimedean
  functional $v(f) = f(\mathtt{true}) - \epsilon f(\mathtt{false}) \in \mathbb{R}((\epsilon))$
  defines a totally preordered linear space whose strict part respects both `gambleUnifGt` ($\gg$)
  and `gambleSimplyGt` ($\gtrdot$), yet violates both $\gg$-coherence and $\gtrdot$-coherence.
- `not_archimedean_linear_of_isComparativePrevisionSystem_only`: on `Ω = Bool` and `L = ⊤`,
  `IsComparativePrevisionSystem` without `IsDeFinettiCoherent` does not imply that $\succ$ respects
  $\gg$ (line 446).
- `not_bbEtheorem_cs3_false_rho` and `not_bbEtheorem_cs3_nonempty_rho`: without
  $\mathbf{1} \succ \mathbf{0}$, a $\rho$-coherent weak order on a linear space containing all
  constant gambles need not admit any $\mathbb{F}$-valued expectation representation (shown both
  for $\rho = \mathrm{False}$ and for a nonempty asymptotic dominance order on $\mathbb{N}$).
- `not_coherencyexample_without_add_gambleLe` and
  `not_exists_complete_isRhoCoherent_extension_of_respects`: on `Ω = Fin 3`, a strict linear
  preorder $\rho$ respected by $>$ (without `gambleLe`-compatibility) admits a $\rho$-increasing
  $\mathbb{R}$-valued expectation on $L$ (hence a $\rho$-coherent system) with no complete
  $\rho$-coherent extension or $\rho$-increasing $\mathbb{F}$-valued expectation extension to all
  gambles.

## Source correspondence

`main.tex` (`\label{bbEtheorem}`, lines 432–447 & 772–780;
`\label{coherencyexample}`, lines 537–541).
-/

@[expose] public section

open scoped HahnSeries

namespace Papers.arxiv_2508_00294

open scoped Papers.arxiv_2508_00294

universe u

/-- Counterexample on `Ω = Bool`, `L = ⊤` via
$v(f) = f(\mathtt{true}) - \epsilon f(\mathtt{false}) \in \mathbb{R}((\epsilon))$: a totally
preordered linear space whose strict part respects both `gambleUnifGt` ($\gg$) and
`gambleSimplyGt` ($\gtrdot$) need not be $\gg$-coherent or $\gtrdot$-coherent without monotonicity
under `gambleLe`. -/
theorem not_bbEtheorem_cs2_without_gambleLe_mono :
    ∃ pref : (Bool → ℝ) → (Bool → ℝ) → Prop,
      IsTotallyPreorderedLinearSpaceOn (⊤ : Submodule ℝ (Bool → ℝ)) pref ∧
      RelRespects ((⊤ : Submodule ℝ (Bool → ℝ)) : Set (Bool → ℝ))
        (strictPref pref) gambleUnifGt ∧
      RelRespects ((⊤ : Submodule ℝ (Bool → ℝ)) : Set (Bool → ℝ))
        (strictPref pref) gambleSimplyGt ∧
      ¬ IsDeFinettiCoherent ((⊤ : Submodule ℝ (Bool → ℝ)) : Set (Bool → ℝ)) pref ∧
      ¬ IsRhoCoherent ((⊤ : Submodule ℝ (Bool → ℝ)) : Set (Bool → ℝ)) pref gambleSimplyGt := by
  let v (f : Bool → ℝ) : Lex ℝ⟦ℤ⟧ :=
    toLex (HahnSeries.single (0 : ℤ) (f true) - HahnSeries.single (1 : ℤ) (f false))
  let pref (f g : Bool → ℝ) : Prop := v g ≤ v f
  have hv_lin : ∀ (α : ℝ) (x z : Bool → ℝ), v (α • x + z) = α • v x + v z := by
    intro α x z; apply ofLex.injective; ext k
    simp only [v, ofLex_add, ofLex_smul, ofLex_toLex, HahnSeries.coeff_add, HahnSeries.coeff_smul,
      HahnSeries.coeff_sub, HahnSeries.coeff_single, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> ring
  have hWO : IsWeakOrderOn ((⊤ : Submodule ℝ (Bool → ℝ)) : Set (Bool → ℝ)) pref :=
    ⟨fun f _ g _ ↦ le_total (v g) (v f), ⟨fun _ _ ↦ le_rfl, fun _ _ _ _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩⟩
  have hTP : IsTotallyPreorderedLinearSpaceOn (⊤ : Submodule ℝ (Bool → ℝ)) pref := by
    refine ⟨hWO, fun x y z _ _ _ α hα ↦ ?_⟩; simp only [pref, hv_lin]
    refine ⟨fun h ↦ add_le_add_left (smul_le_smul_of_nonneg_left h hα.le) (v z), fun h ↦ ?_⟩
    have h' := smul_le_smul_of_nonneg_left (le_of_add_le_add_right h) (inv_pos.mpr hα).le
    rwa [smul_smul, inv_mul_cancel₀ hα.ne', one_smul, smul_smul, inv_mul_cancel₀ hα.ne',
      one_smul] at h'
  have hresp_simply : RelRespects ((⊤ : Submodule ℝ (Bool → ℝ)) : Set (Bool → ℝ))
      (strictPref pref) gambleSimplyGt := by
    refine RelRespects.of_isStrictPreorderOn
      (by simpa [Submodule.top_coe] using isStrictPreorderOn_univ_gambleSimplyGt)
      hWO.2.isStrictPreorderOn_relAp fun f _ g _ hfg ↦ ?_
    rw [strictPref_iff, not_le]
    have hlt : v g < v f := (HahnSeries.lt_iff _ _).mpr ⟨0, fun j hj ↦ by
        simp [v, HahnSeries.coeff_single_of_ne hj.ne,
          HahnSeries.coeff_single_of_ne (by omega : j ≠ 1)],
      by simpa [v] using hfg true⟩
    exact ⟨hlt.le, hlt⟩
  have hresp_unif := hresp_simply.trans
    (by simpa [Submodule.top_coe] using relRespects_univ_gambleSimplyGt_gambleUnifGt)
  let g₀ : Bool → ℝ := fun b ↦ if b then 0 else 1
  have hlt : v g₀ < v 0 := (HahnSeries.lt_iff _ _).mpr ⟨1, fun j hj ↦ by
      rcases lt_or_eq_of_le (by omega : j ≤ 0) with hj0 | rfl
      · simp [v, g₀, HahnSeries.coeff_single_of_ne hj.ne]
      · simp [v, g₀],
    by simp [v, g₀]⟩
  have hnot_unif : ¬ IsDeFinettiCoherent ((⊤ : Submodule ℝ (Bool → ℝ)) : Set (Bool → ℝ)) pref :=
    fun hCoh ↦ (isDeFinettiCoherent_iff.mp hCoh) 1 Nat.one_pos (fun _ ↦ 0) (fun _ ↦ g₀)
      (fun _ ↦ 1) (fun _ ↦ trivial) (fun _ ↦ trivial) (fun _ ↦ zero_lt_one)
      ⟨fun _ ↦ hlt.le, fun b ↦ by cases b <;> simp [g₀], Or.inl ⟨0, not_le_of_gt hlt⟩⟩
  exact ⟨pref, hTP, hresp_unif, hresp_simply, hnot_unif,
    fun hCoh ↦ hnot_unif (hCoh.mono_rel fun _ _ h ↦ h.gambleSimplyGt)⟩

/-- Without `IsDeFinettiCoherent`, `IsComparativePrevisionSystem` on `L = ⊤` (`Ω = Bool`) does not
imply that $\succ$ respects $\gg$. -/
theorem not_archimedean_linear_of_isComparativePrevisionSystem_only :
    ∃ pref : (Bool → ℝ) → (Bool → ℝ) → Prop,
      IsComparativePrevisionSystem ((⊤ : Submodule ℝ (Bool → ℝ)) : Set (Bool → ℝ)) pref ∧
      ¬ RelRespects ((⊤ : Submodule ℝ (Bool → ℝ)) : Set (Bool → ℝ))
        (strictPref pref) gambleUnifGt :=
  ⟨fun _ _ ↦ True, ⟨fun f _ ↦ isBoundedGamble_of_finite f, fun _ _ _ _ ↦ Or.inl trivial,
    fun _ _ ↦ ⟨0, trivial, ⟨trivial, trivial⟩⟩⟩, fun hR ↦
    (hR.relExtends.2.1 _ trivial _ trivial
      (gambleUnifGt_constGamble_iff.mpr zero_lt_one)).2 trivial⟩

/-- Counterexample to unmodified CS3 for the empty strict preorder $\rho = \mathrm{False}$. -/
theorem not_bbEtheorem_cs3_false_rho {Ω : Type u} :
    let rho : (Ω → ℝ) → (Ω → ℝ) → Prop := fun _ _ ↦ False
    let pref : (Ω → ℝ) → (Ω → ℝ) → Prop := fun _ _ ↦ True
    IsStrictPreorderedLinearSpaceOn (⊤ : Submodule ℝ (Ω → ℝ)) rho ∧
    RelRespects Set.univ gambleWeakGt rho ∧
    IsWeakOrderOn ((⊤ : Submodule ℝ (Ω → ℝ)) : Set (Ω → ℝ)) pref ∧
    IsRhoCoherent ((⊤ : Submodule ℝ (Ω → ℝ)) : Set (Ω → ℝ)) pref rho ∧
    ¬ ∃ (F : Type u) (_ : Field F) (_ : LinearOrder F) (_ : IsStrictOrderedRing F)
        (_ : Algebra ℝ F) (E : (Ω → ℝ) → F),
        IsFieldExpectation F ((⊤ : Submodule ℝ (Ω → ℝ)) : Set (Ω → ℝ)) E ∧
        RepresentsExpectation ((⊤ : Submodule ℝ (Ω → ℝ)) : Set (Ω → ℝ)) pref E := by
  dsimp only
  have hsp : IsStrictPreorderOn Set.univ (fun _ _ : Ω → ℝ ↦ False) :=
    ⟨fun _ _ ↦ id, fun _ _ _ _ _ _ h _ ↦ h⟩
  refine ⟨⟨by simp [Submodule.top_coe], fun _ _ _ _ _ _ _ _ ↦ Iff.rfl⟩,
    RelRespects.of_isStrictPreorderOn hsp isStrictPreorderOn_univ_gambleWeakGt
      (fun _ _ _ _ h ↦ h.elim),
    ⟨fun _ _ _ _ ↦ Or.inl trivial, ⟨fun _ _ ↦ trivial, fun _ _ _ _ _ _ _ _ ↦ trivial⟩⟩,
    by rw [isRhoCoherent_iff]; intro _ _ _ _ _ _ _ _ ⟨_, _, hd⟩
       exact hd.elim (fun ⟨_, hk⟩ ↦ hk trivial) id, ?_⟩
  rintro ⟨F, _, _, _, _, E, hE, hrep⟩
  have h01 : E (constGamble 1) ≤ E (constGamble 0) := (hrep trivial trivial).mp trivial
  rw [hE.map_one trivial, constGamble_zero, hE.map_zero_of_submodule] at h01
  exact not_le_of_gt zero_lt_one h01

/-- Counterexample to unmodified CS3 with a **nonempty** strict linear preorder $\rho$ respected
by $>$ on $\Omega = \mathbb{N}$: affine gambles $f(n) = a + b n$ ordered by slope $b$ satisfy
$\mathbf{1} \sim \mathbf{0}$, precluding any $\mathbb{F}$-valued expectation representation. -/
theorem not_bbEtheorem_cs3_nonempty_rho :
    ∃ (rho : (ℕ → ℝ) → (ℕ → ℝ) → Prop) (L : Submodule ℝ (ℕ → ℝ))
      (pref : (ℕ → ℝ) → (ℕ → ℝ) → Prop),
      (∃ f g : ℕ → ℝ, rho f g) ∧ (∀ c : ℝ, constGamble c ∈ L) ∧
      IsStrictPreorderedLinearSpaceOn (⊤ : Submodule ℝ (ℕ → ℝ)) rho ∧
      RelRespects Set.univ gambleWeakGt rho ∧ IsWeakOrderOn (L : Set (ℕ → ℝ)) pref ∧
      IsRhoCoherent (L : Set (ℕ → ℝ)) pref rho ∧
      ¬ ∃ (F : Type) (_ : Field F) (_ : LinearOrder F) (_ : IsStrictOrderedRing F)
          (_ : Algebra ℝ F) (E : (ℕ → ℝ) → F),
          IsFieldExpectation F (L : Set (ℕ → ℝ)) E ∧
          RepresentsExpectation (L : Set (ℕ → ℝ)) pref E := by
  let rho (f g : ℕ → ℝ) : Prop :=
    gambleLe g f ∧ ∀ M : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M ≤ f n - g n
  let L : Submodule ℝ (ℕ → ℝ) :=
    { carrier := {f : ℕ → ℝ | ∀ n : ℕ, f n = f 0 + (f 1 - f 0) * (n : ℝ)}
      zero_mem' := fun _ ↦ by simp
      add_mem' := fun {f g} hf hg n ↦ by simp only [Pi.add_apply]; rw [hf n, hg n]; ring
      smul_mem' := fun r {f} hf n ↦ by simp only [Pi.smul_apply, smul_eq_mul]; rw [hf n]; ring }
  let pref (f g : ℕ → ℝ) : Prop := g 1 - g 0 ≤ f 1 - f 0
  have hsp : IsStrictPreorderOn Set.univ rho :=
    ⟨fun f _ ⟨_, hM⟩ ↦ let ⟨N, hN⟩ := hM 1; by linarith [hN N le_rfl],
      fun f _ g _ h _ ⟨hle₁, hM₁⟩ ⟨hle₂, hM₂⟩ ↦ ⟨fun n ↦ (hle₂ n).trans (hle₁ n), fun M ↦ by
        obtain ⟨N₁, hN₁⟩ := hM₁ M; obtain ⟨N₂, hN₂⟩ := hM₂ 0
        exact ⟨max N₁ N₂, fun n hn ↦ by
          linarith [hN₁ n ((le_max_left _ _).trans hn), hN₂ n ((le_max_right _ _).trans hn)]⟩⟩⟩
  have hrho : IsStrictPreorderedLinearSpaceOn (⊤ : Submodule ℝ (ℕ → ℝ)) rho := by
    refine ⟨by simpa [Submodule.top_coe] using hsp, fun x y z _ _ _ α hα ↦ ⟨fun ⟨hle, hM⟩ ↦ ?_,
      fun ⟨hle, hM⟩ ↦ ?_⟩⟩
    · refine ⟨(isLinearCompatibleOn_top_gambleLe trivial trivial trivial hα).mp hle, fun M ↦ ?_⟩
      obtain ⟨N, hN⟩ := hM (M / α); refine ⟨N, fun n hn ↦ ?_⟩
      have h := mul_le_mul_of_nonneg_left (hN n hn) hα.le
      rw [mul_div_cancel₀ M hα.ne'] at h; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · refine ⟨(isLinearCompatibleOn_top_gambleLe trivial trivial trivial hα).mpr hle, fun M ↦ ?_⟩
      obtain ⟨N, hN⟩ := hM (α * M); refine ⟨N, fun n hn ↦ ?_⟩
      have h := hN n hn; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
      exact (mul_le_mul_iff_right₀ hα).mp (by linarith)
  have hresp : RelRespects Set.univ gambleWeakGt rho :=
    RelRespects.of_isStrictPreorderOn hsp isStrictPreorderOn_univ_gambleWeakGt
      fun f _ g _ ⟨hle, hM⟩ ↦ ⟨hle, let ⟨N, hN⟩ := hM 1; ⟨N, by linarith [hN N le_rfl]⟩⟩
  have hWO : IsWeakOrderOn (L : Set (ℕ → ℝ)) pref :=
    ⟨fun f _ g _ ↦ le_total (g 1 - g 0) (f 1 - f 0),
      ⟨fun _ _ ↦ le_rfl, fun _ _ _ _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩⟩
  have hTP : IsTotallyPreorderedLinearSpaceOn L pref := ⟨hWO, fun x y z _ _ _ α hα ↦ by
    simp only [pref, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ (mul_le_mul_iff_right₀ hα).mp (by linarith)⟩⟩
  have hmono : ∀ f ∈ L, ∀ g ∈ L, gambleLe g f → pref f g := fun f hf g hg hle ↦ by
    dsimp only [pref]; by_contra! hlt
    obtain ⟨N, hN⟩ := exists_nat_gt ((f 0 - g 0) / ((g 1 - g 0) - (f 1 - f 0)))
    have hmul := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hN
    have hn := hle N; rw [hf N, hg N] at hn; linarith
  have hR : RelRespects (L : Set (ℕ → ℝ)) (strictPref pref) rho :=
    RelRespects.of_isStrictPreorderOn
      ⟨fun a _ ↦ hsp.1 a trivial, fun a _ b _ c _ ↦ hsp.2 a trivial b trivial c trivial⟩
      hWO.2.isStrictPreorderOn_relAp fun f hf g hg ⟨hle, hM⟩ ↦ ⟨hmono f hf g hg hle, fun hgf ↦ by
        obtain ⟨N, hN⟩ := hM (f 0 - g 0 + 1); have h := hN N le_rfl; rw [hf N, hg N] at h
        nlinarith [Nat.cast_nonneg (α := ℝ) N, (show f 1 - f 0 ≤ g 1 - g 0 from hgf)]⟩
  refine ⟨rho, L, pref, ⟨fun n ↦ (n : ℝ), 0, fun n ↦ Nat.cast_nonneg n, fun M ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt M
      exact ⟨N, fun n hn ↦ by simp; linarith [show (N : ℝ) ≤ n by exact_mod_cast hn]⟩⟩,
    fun c n ↦ by simp, hrho, hresp, hWO, (bbEtheorem_cs2 hWO hrho hresp).mpr ⟨hTP, hmono, hR⟩, ?_⟩
  rintro ⟨F, _, _, _, _, E, hE, hrep⟩
  have h01 : E (constGamble 1) ≤ E (constGamble 0) :=
    (hrep (fun n ↦ by simp) (fun n ↦ by simp)).mp (by simp [pref])
  rw [hE.map_one (fun n ↦ by simp), constGamble_zero, hE.map_zero_of_submodule] at h01
  exact not_le_of_gt zero_lt_one h01

/-- Counterexample on `Ω = Fin 3` showing that without `gambleLe`-compatibility of $\rho$, a
$\rho$-increasing $\mathbb{R}$-valued expectation on $L$ need not extend to all gambles. -/
theorem not_coherencyexample_without_add_gambleLe :
    ∃ (rho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) (L : Submodule ℝ (Fin 3 → ℝ))
      (P : (Fin 3 → ℝ) → ℝ),
      (∀ c : ℝ, constGamble c ∈ L) ∧
      IsStrictPreorderedLinearSpaceOn (⊤ : Submodule ℝ (Fin 3 → ℝ)) rho ∧
      RelRespects Set.univ gambleWeakGt rho ∧
      IsFieldExpectation ℝ (L : Set (Fin 3 → ℝ)) P ∧
      IsRhoIncreasing ℝ (L : Set (Fin 3 → ℝ)) rho P ∧
      ¬ ∃ (F : Type) (_ : Field F) (_ : LinearOrder F) (_ : IsStrictOrderedRing F)
          (_ : Algebra ℝ F) (E : (Fin 3 → ℝ) → F),
          IsFieldExpectation F Set.univ E ∧ IsRhoIncreasing F Set.univ rho E ∧
          ∀ f ∈ L, E f = algebraMap ℝ F (P f) := by
  let rho (f g : Fin 3 → ℝ) : Prop := f 0 = g 0 ∧ f 1 = g 1 ∧ g 2 < f 2
  let L : Submodule ℝ (Fin 3 → ℝ) :=
    { carrier := {f : Fin 3 → ℝ | f 1 = f 2}
      zero_mem' := rfl
      add_mem' := fun {f g} hf hg ↦ by change f 1 + g 1 = f 2 + g 2; rw [hf, hg]
      smul_mem' := fun r {f} hf ↦ congrArg (r * ·) hf }
  let P (f : Fin 3 → ℝ) : ℝ := f 0
  have hsp : IsStrictPreorderOn Set.univ rho :=
    ⟨fun _ _ h ↦ lt_irrefl _ h.2.2,
      fun _ _ _ _ _ _ h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₂.2.2.trans h₁.2.2⟩⟩
  have hrho : IsStrictPreorderedLinearSpaceOn (⊤ : Submodule ℝ (Fin 3 → ℝ)) rho := by
    refine ⟨by simpa [Submodule.top_coe] using hsp, fun x y z _ _ _ α hα ↦ ?_⟩
    simp only [rho, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by rw [h0], by rw [h1],
        add_lt_add_left (mul_lt_mul_of_pos_left h2 hα) _⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨(mul_right_inj' hα.ne').mp (by linarith),
        (mul_right_inj' hα.ne').mp (by linarith), (mul_lt_mul_iff_right₀ hα).mp (by linarith)⟩⟩
  have hresp : RelRespects Set.univ gambleWeakGt rho :=
    RelRespects.of_isStrictPreorderOn hsp isStrictPreorderOn_univ_gambleWeakGt
      fun f _ g _ ⟨h0, h1, h2⟩ ↦ ⟨fun i ↦ by fin_cases i; exacts [h0.ge, h1.ge, h2.le], ⟨2, h2⟩⟩
  have hP : IsFieldExpectation ℝ (L : Set (Fin 3 → ℝ)) P :=
    ⟨fun _ ↦ rfl, fun _ _ _ _ _ _ _ ↦ by simp [P], fun _ _ _ _ hle ↦ hle 0⟩
  have hinc : IsRhoIncreasing ℝ (L : Set (Fin 3 → ℝ)) rho P :=
    fun f g hf hg ⟨_, h1, h2⟩ ↦
      False.elim (by change f 1 = f 2 at hf; change g 1 = g 2 at hg; linarith)
  refine ⟨rho, L, P, fun _ ↦ rfl, hrho, hresp, hP, hinc, ?_⟩
  rintro ⟨F, _, _, _, _, E, hE, hinc_E, hext⟩
  let u : Fin 3 → ℝ := ![0, 1, 1]; let v : Fin 3 → ℝ := ![0, 0, 1]
  have hEu : E u = 0 := by simpa [P, u] using hext u (rfl : u 1 = u 2)
  have hE0 : E 0 = 0 := hE.map_zero (Set.mem_univ 0)
  have h0v : E 0 ≤ E v := hE.mono_gambleLe (Set.mem_univ v) (Set.mem_univ 0)
    (fun i ↦ by fin_cases i <;> simp [v])
  have hvu : E v ≤ E u := hE.mono_gambleLe (Set.mem_univ u) (Set.mem_univ v)
    (fun i ↦ by fin_cases i <;> simp [u, v])
  have hEv_lt : E 0 < E v := hinc_E (Set.mem_univ v) (Set.mem_univ 0)
    ⟨by simp [v], by simp [v], by simp [v]⟩
  linarith

/-- Counterexample showing that for an arbitrary strict linear preorder $\rho$ respected by $>$,
a $\rho$-coherent system need not admit any complete $\rho$-coherent extension to all gambles. -/
theorem not_exists_complete_isRhoCoherent_extension_of_respects :
    ∃ (rho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) (X : Set (Fin 3 → ℝ))
      (pref : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop),
      IsStrictPreorderedLinearSpaceOn (⊤ : Submodule ℝ (Fin 3 → ℝ)) rho ∧
      RelRespects Set.univ gambleWeakGt rho ∧ IsRhoCoherent X pref rho ∧
      ¬ ∃ pref' : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop,
        RelExtends X pref Set.univ pref' ∧ IsCompleteOn Set.univ pref' ∧
        IsRhoCoherent Set.univ pref' rho := by
  obtain ⟨rho, L, P, hconst, hrho, hresp, hP, hinc, hno_ext⟩ :=
    not_coherencyexample_without_add_gambleLe
  let pref (f g : Fin 3 → ℝ) : Prop := P g ≤ P f
  obtain ⟨hCoh, h10⟩ := isRhoCoherent_of_isFieldExpectation_represents hconst hP hinc
    (fun _ _ _ _ ↦ Iff.rfl)
  refine ⟨rho, L, pref, hrho, hresp, hCoh, ?_⟩
  rintro ⟨pref', hExt, hComp, hCoh_top⟩
  have hWO_top : IsWeakOrderOn ((⊤ : Submodule ℝ (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) pref' := by
    simpa [Submodule.top_coe] using hComp.isWeakOrderOn_of_isRhoCoherent hCoh_top
  obtain ⟨F, _, _, _, _, E, hE, hinc_E, hrep_E⟩ :=
    (bbEtheorem_cs3_iff_of_strictPref_one_zero (fun _ ↦ trivial) hWO_top hrho hresp).mp
      ⟨by simpa [Submodule.top_coe] using hCoh_top, hExt.2.2 _ (hconst 1) _ (hconst 0) h10⟩
  refine hno_ext ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, E,
    by simpa [Submodule.top_coe] using hE, by simpa [Submodule.top_coe] using hinc_E,
    fun f hf ↦ ?_⟩
  have hPc : P (constGamble (P f)) = P f := by
    simpa using hP.map_constGamble_of_submodule hconst (P f)
  have hp' : indif pref' f (constGamble (P f)) :=
    ⟨hExt.2.1 _ hf _ (hconst (P f)) (le_of_eq hPc),
      hExt.2.1 _ (hconst (P f)) _ hf (le_of_eq hPc.symm)⟩
  rw [(hrep_E.indif_iff (hf := trivial) (hg := trivial)).mp hp',
    hE.map_constGamble_of_submodule (fun _ ↦ trivial) (P f)]

end Papers.arxiv_2508_00294
