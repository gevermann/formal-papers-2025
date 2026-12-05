module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Joaquim Fernandes, "Equivalence of
   Halting Problem to Convergence of Power Series", arXiv:2509.16270 (v1),
   https://arxiv.org/abs/2509.16270. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16270.Sigma2Reduction

/-!
# Section 5: Refutation of Theorem 5 (Step 4) and Theorem 6, and Proof of Corollary 3

This module formalizes Section 5 of Antonio Joaquim Fernandes, *Equivalence of Halting Problem to
Convergence of Power Series* (`arXiv:2509.16270v1`, `main.tex`, lines 363–385), together with the
arithmetical-hierarchy refutation of Theorem 5's Steps 1 and 4 (`main.tex`, lines 314–361), building
on the $\emptyset''$-reduction in `Papers.arxiv_2509_16270.Sigma2Reduction`.

## Main Results

- **Refutation of Theorem 5, Steps 1 & 4** (`main.tex`, lines 314–318, 345–361):
  `refute_theorem5_step4_not_pi2_sigma2` and `refute_theorem5_step4_canonical_not_pi2_sigma2`:
  convergence of computable power series at $z = 1$ is **not** $\Pi^0_2$ (and not $\Delta^0_2$),
  and divergence at $z = 1$ is **not** $\Sigma^0_2$.
- **Refutation of Theorem 6** (`main.tex`, lines 365–381):
  `refute_theorem6_not_turingEquivalent_haltingProblem`, `refute_theorem6_fixed_nonzero`,
  `theorem6_strict_turing_hierarchy`, and `refute_theorem6_everywhere`: arbitrary computable power
  series convergence (at $z = 1$, at any fixed $z_0 \neq 0$, at some $z \neq 0$, or everywhere on
  $\mathbb{C}$) is **strictly harder** than the Halting Problem in both Turing reducibility (`≤ᵀ`)
  and many-one reducibility (`≤₀`), refuting the claimed computational equivalence of (1)–(3).
- **Sound & Independent Corollary 3** (`main.tex`, lines 383–385):
  `corollary3_undecidable_arbitrary_real_series_at_one`,
  `corollary3_undecidable_arbitrary_complex_series_at_one`,
  `corollary3_undecidable_arbitrary_complex_series_nonzero`,
  `corollary3_undecidable_convergentRealSeriesAtOneCodes`,
  `corollary3_undecidable_convergentComplexSeriesAtOneCodes`,
  `corollary3_undecidable_convergentComplexSeriesNonzeroCodes`, and
  `corollary3_undecidable_convergentComplexSeriesEverywhereCodes`: proved directly from Section 3
  without relying on the refuted Theorems 4–6.
-/

public section

namespace Papers.arxiv_2509_16270

open Set Computability TauCeti.ArithmeticalHierarchy
  PaperLib.Computability PaperLib.ArithmeticalHierarchy

/-! ### Refutation of Theorem 5 (Steps 1 & 4: $\Pi_2 / \Sigma_2$ Classification Error) -/

/-- **Refutation of Theorem 5, Steps 1 & 4** (`main.tex`, lines 314–318, 345–361,
`arXiv:2509.16270v1`): for **any** decision set `S₁ : Set Nat.Partrec.Code` that agrees with
convergence at $z = 1$ on all valid computable real power series codes, `S₁` is neither $\Pi^0_2$
nor $\Delta^0_2$, and its complement (divergence at $z = 1$) is not $\Sigma^0_2$. -/
theorem refute_theorem5_step4_not_pi2_sigma2
    (S₁ : Set Nat.Partrec.Code)
    (hS₁ : ∀ (c : Nat.Partrec.Code) (a : ℕ → ℝ),
      IsRealSeriesCode c a → (c ∈ S₁ ↔ RealSeriesConvergesAtOne a)) :
    ManyOneReducible (· ∈ Set.jump^[2] (∅ : Set ℕ)) (· ∈ S₁) ∧
    ¬ IsPi (∅ : Set ℕ) 2 (· ∈ S₁) ∧
    ¬ IsSigma (∅ : Set ℕ) 2 (· ∉ S₁) ∧
    ¬ IsDelta (∅ : Set ℕ) 2 (· ∈ S₁) := by
  obtain ⟨codeR, _, a, hcodeR_comp, _, hcodeR, _, hspec⟩ := exists_sigma2_series_reduction
  have hred : ManyOneReducible (· ∈ Set.jump^[2] (∅ : Set ℕ)) (· ∈ S₁) :=
    ⟨codeR, hcodeR_comp, fun x ↦ (hspec x).1.trans (hS₁ (codeR x) _ (hcodeR x)).symm⟩
  have hnotPi : ¬ IsPi (∅ : Set ℕ) 2 (· ∈ S₁) := by
    intro hpi
    have hpre : IsPi (∅ : Set ℕ) 2 (fun x : ℕ ↦ codeR x ∈ S₁) :=
      hpi.preimage hcodeR_comp.computableIn
    have hjump_pi : IsPi (∅ : Set ℕ) 2 (· ∈ Set.jump^[2] (∅ : Set ℕ)) :=
      hpre.of_eq fun x ↦ ((hspec x).1.trans (hS₁ (codeR x) _ (hcodeR x)).symm).symm
    exact not_isPi_succ_mem_iterate_jump (∅ : Set ℕ) 1 hjump_pi
  have hnotSig : ¬ IsSigma (∅ : Set ℕ) 2 (· ∉ S₁) := by
    rwa [isSigma_not_iff]
  have hnotDelta : ¬ IsDelta (∅ : Set ℕ) 2 (· ∈ S₁) := fun hD ↦
    hnotPi (isDelta_iff.mp hD).2
  exact ⟨hred, hnotPi, hnotSig, hnotDelta⟩

/-- Instantiation of `refute_theorem5_step4_not_pi2_sigma2` on the canonical code set
`ConvergentRealSeriesAtOneCodes`. -/
theorem refute_theorem5_step4_canonical_not_pi2_sigma2 :
    ¬ IsPi (∅ : Set ℕ) 2 (· ∈ ConvergentRealSeriesAtOneCodes) ∧
    ¬ IsSigma (∅ : Set ℕ) 2 (· ∉ ConvergentRealSeriesAtOneCodes) ∧
    ¬ IsDelta (∅ : Set ℕ) 2 (· ∈ ConvergentRealSeriesAtOneCodes) := by
  have h := refute_theorem5_step4_not_pi2_sigma2 ConvergentRealSeriesAtOneCodes fun c a hc ↦
    mem_convergentRealSeriesAtOneCodes_iff.trans
      ⟨fun ⟨a', ha', hconv⟩ ↦ by rwa [isRealSeriesCode_unique hc ha'], fun hconv ↦ ⟨a, hc, hconv⟩⟩
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-! ### Refutation of Theorem 6 (No Turing or Many-One Equivalence to the Halting Problem) -/

private theorem not_equiv_haltingProblem_of_sigma2_reducible {S : Set Nat.Partrec.Code}
    (hred : ManyOneReducible (· ∈ Set.jump^[2] (∅ : Set ℕ)) (· ∈ S)) :
    ¬ TuringReducible (encodedCodeSet S).oracle haltingProblemNat.oracle ∧
    ¬ TuringEquivalent (encodedCodeSet S).oracle haltingProblemNat.oracle ∧
    ¬ ManyOneReducible (· ∈ S) (· ∈ HaltingProblem) ∧
    ¬ ManyOneEquiv (· ∈ S) (· ∈ HaltingProblem) := by
  obtain ⟨f, hf, hspec⟩ := hred
  have hredNat : ManyOneReducible (· ∈ Set.jump^[2] (∅ : Set ℕ)) (· ∈ encodedCodeSet S) :=
    ⟨fun x ↦ Encodable.encode (f x), Primrec.encode.to_comp.comp hf,
      fun x ↦ (hspec x).trans encode_mem_encodedCodeSet_iff.symm⟩
  have hT_jump2 : TuringReducible (Set.jump^[2] (∅ : Set ℕ)).oracle (encodedCodeSet S).oracle :=
    hredNat.turingReducible_oracle
  have hnotT : ¬ TuringReducible (encodedCodeSet S).oracle haltingProblemNat.oracle := by
    intro hle
    have hle1 : TuringReducible (Set.jump^[2] (∅ : Set ℕ)).oracle
        (Set.jump^[1] (∅ : Set ℕ)).oracle :=
      (hT_jump2.trans hle).trans turingEquivalent_haltingProblemNat_jump.1
    exact Set.not_iterate_jump_turingReducible_of_lt (Z := ∅) (by decide : 1 < 2) hle1
  have hnotM : ¬ ManyOneReducible (· ∈ S) (· ∈ HaltingProblem) := by
    intro hm
    obtain ⟨g, hg, hg_spec⟩ := hm
    have hmNat : ManyOneReducible (· ∈ encodedCodeSet S) (· ∈ haltingProblemNat) :=
      ⟨fun n ↦ Encodable.encode (g (Denumerable.ofNat Nat.Partrec.Code n)),
        Primrec.encode.to_comp.comp (hg.comp (Computable.ofNat Nat.Partrec.Code)),
        fun n ↦ (mem_encodedCodeSet_iff (S := S) (n := n)).trans
          ((hg_spec _).trans encode_mem_haltingProblemNat_iff.symm)⟩
    exact hnotT hmNat.turingReducible_oracle
  exact ⟨hnotT, fun heq ↦ hnotT heq.1, hnotM, fun heq ↦ hnotM heq.1⟩

/-- **Literal Refutation of Theorem 6 (Universal over Valid-Code Extensions)** (`main.tex`,
lines 365–381, `arXiv:2509.16270v1`): for **any** code sets `S_real1`, `S_comp1`, `S_nz` agreeing
with real $z = 1$ convergence, complex $z = 1$ convergence, and complex nonzero-$z$ convergence on
valid computable power series codes, none of them is Turing equivalent (`TuringEquivalent`) or
many-one equivalent (`ManyOneEquiv`) to the Halting Problem. -/
theorem refute_theorem6_not_turingEquivalent_haltingProblem
    (S_real1 S_comp1 S_nz : Set Nat.Partrec.Code)
    (hR1 : ∀ (c : Nat.Partrec.Code) (a : ℕ → ℝ),
      IsRealSeriesCode c a → (c ∈ S_real1 ↔ RealSeriesConvergesAtOne a))
    (hC1 : ∀ (c : Nat.Partrec.Code) (a : ℕ → ℂ),
      IsComplexSeriesCode c a → (c ∈ S_comp1 ↔ PowerSeriesConvergesAt a 1))
    (hNz : ∀ (c : Nat.Partrec.Code) (a : ℕ → ℂ),
      IsComplexSeriesCode c a → (c ∈ S_nz ↔ ∃ z : ℂ, z ≠ 0 ∧ PowerSeriesConvergesAt a z)) :
    (¬ TuringEquivalent (encodedCodeSet S_real1).oracle haltingProblemNat.oracle ∧
      ¬ ManyOneEquiv (· ∈ S_real1) (· ∈ HaltingProblem)) ∧
    (¬ TuringEquivalent (encodedCodeSet S_comp1).oracle haltingProblemNat.oracle ∧
      ¬ ManyOneEquiv (· ∈ S_comp1) (· ∈ HaltingProblem)) ∧
    (¬ TuringEquivalent (encodedCodeSet S_nz).oracle haltingProblemNat.oracle ∧
      ¬ ManyOneEquiv (· ∈ S_nz) (· ∈ HaltingProblem)) := by
  obtain ⟨codeR, codeC, _, hcodeR_comp, hcodeC_comp, hcodeR, hcodeC, hspec⟩ :=
    exists_sigma2_series_reduction
  have h1 := not_equiv_haltingProblem_of_sigma2_reducible (S := S_real1)
    ⟨codeR, hcodeR_comp, fun x ↦ (hspec x).1.trans (hR1 (codeR x) _ (hcodeR x)).symm⟩
  have h2 := not_equiv_haltingProblem_of_sigma2_reducible (S := S_comp1)
    ⟨codeC, hcodeC_comp, fun x ↦ (hspec x).2.1.trans (hC1 (codeC x) _ (hcodeC x)).symm⟩
  have h3 := not_equiv_haltingProblem_of_sigma2_reducible (S := S_nz)
    ⟨codeC, hcodeC_comp, fun x ↦ (hspec x).2.2.1.trans (hNz (codeC x) _ (hcodeC x)).symm⟩
  exact ⟨⟨h1.2.1, h1.2.2.2⟩, ⟨h2.2.1, h2.2.2.2⟩, ⟨h3.2.1, h3.2.2.2⟩⟩

/-- **Refutation of Theorem 6 at Any Fixed Nonzero Point $z_0 \neq 0$**: for any fixed $z_0 \neq 0$
and any code set `S_z0` agreeing with convergence at $z_0$ on all valid computable complex power
series codes, `S_z0` is neither Turing equivalent nor many-one equivalent to the Halting Problem. -/
theorem refute_theorem6_fixed_nonzero (z₀ : ℂ) (hz₀ : z₀ ≠ 0) (S_z0 : Set Nat.Partrec.Code)
    (hS : ∀ (c : Nat.Partrec.Code) (a : ℕ → ℂ),
      IsComplexSeriesCode c a → (c ∈ S_z0 ↔ PowerSeriesConvergesAt a z₀)) :
    ¬ TuringEquivalent (encodedCodeSet S_z0).oracle haltingProblemNat.oracle ∧
    ¬ ManyOneEquiv (· ∈ S_z0) (· ∈ HaltingProblem) := by
  obtain ⟨_, codeC, _, _, hcodeC_comp, _, hcodeC, hspec⟩ := exists_sigma2_series_reduction
  have h := not_equiv_haltingProblem_of_sigma2_reducible (S := S_z0)
    ⟨codeC, hcodeC_comp, fun x ↦
      ⟨fun hx ↦ (hS (codeC x) _ (hcodeC x)).mpr ((hspec x).2.2.2.mp hx z₀),
        fun hmem ↦ (hspec x).2.2.1.mpr ⟨z₀, hz₀, (hS (codeC x) _ (hcodeC x)).mp hmem⟩⟩⟩
  exact ⟨h.2.1, h.2.2.2⟩

private theorem turingReducible_haltingProblemNat_of_programDiverges_code
    {S : Set Nat.Partrec.Code} {code : Nat.Partrec.Code × ℕ → Nat.Partrec.Code}
    (hcode_comp : Computable code)
    (hiff : ∀ px : Nat.Partrec.Code × ℕ, ProgramDiverges px.1 px.2 ↔ code px ∈ S) :
    TuringReducible haltingProblemNat.oracle (encodedCodeSet S).oracle := by
  have hm_compl : ManyOneReducible (· ∈ haltingProblemNatᶜ) (· ∈ encodedCodeSet S) := by
    refine ⟨fun n ↦ Encodable.encode (code (Denumerable.ofNat (Nat.Partrec.Code × ℕ) n)),
      Primrec.encode.to_comp.comp (hcode_comp.comp (Computable.ofNat (Nat.Partrec.Code × ℕ))),
      fun n ↦ ?_⟩
    dsimp only
    let px := Denumerable.ofNat (Nat.Partrec.Code × ℕ) n
    rw [Set.mem_compl_iff, mem_haltingProblemNat_iff, mem_haltingProblem_iff,
      ← programDiverges_iff_not_programHalts, encode_mem_encodedCodeSet_iff]
    exact hiff px
  have hcompl_self : TuringReducible haltingProblemNat.oracle haltingProblemNatᶜ.oracle := by
    have htt := truthTableReducible_compl haltingProblemNatᶜ
    rw [compl_compl] at htt
    exact htt.turingReducible_oracle
  exact hcompl_self.trans hm_compl.turingReducible_oracle

/-- **Strict Turing-Degree Separation (Theorem 6 Refutation on Canonical Sets)**:
the Halting Problem Turing-reduces to arbitrary computable power series convergence (at $z = 1$
and at some $z \neq 0$), whereas the converse Turing reduction fails; in particular, neither
`TuringEquivalent` nor `ManyOneEquiv` holds between the Halting Problem and arbitrary power series
convergence. -/
theorem theorem6_strict_turing_hierarchy :
    (TuringReducible haltingProblemNat.oracle
        (encodedCodeSet ConvergentRealSeriesAtOneCodes).oracle ∧
      ¬ TuringReducible (encodedCodeSet ConvergentRealSeriesAtOneCodes).oracle
        haltingProblemNat.oracle ∧
      ¬ ManyOneEquiv (· ∈ ConvergentRealSeriesAtOneCodes) (· ∈ HaltingProblem)) ∧
    (TuringReducible haltingProblemNat.oracle
        (encodedCodeSet ConvergentComplexSeriesAtOneCodes).oracle ∧
      ¬ TuringReducible (encodedCodeSet ConvergentComplexSeriesAtOneCodes).oracle
        haltingProblemNat.oracle ∧
      ¬ ManyOneEquiv (· ∈ ConvergentComplexSeriesAtOneCodes) (· ∈ HaltingProblem)) ∧
    (TuringReducible haltingProblemNat.oracle
        (encodedCodeSet ConvergentComplexSeriesNonzeroCodes).oracle ∧
      ¬ TuringReducible (encodedCodeSet ConvergentComplexSeriesNonzeroCodes).oracle
        haltingProblemNat.oracle ∧
      ¬ ManyOneEquiv (· ∈ ConvergentComplexSeriesNonzeroCodes) (· ∈ HaltingProblem)) := by
  obtain ⟨codeR2, codeC2, _, hcodeR2_comp, hcodeC2_comp, hcodeR2, hcodeC2, hspec2⟩ :=
    exists_sigma2_series_reduction
  obtain ⟨codeFlipR, hFlipR_comp, hFlipR⟩ := exists_flippedHaltingSeriesRealCode
  obtain ⟨codeFlipC, hFlipC_comp, hFlipC⟩ := exists_flippedHaltingSeriesComplexCode
  obtain ⟨codeHaltC, hHaltC_comp, hHaltC⟩ := exists_haltingSeriesComplexCode
  have hle_R1 : TuringReducible haltingProblemNat.oracle
      (encodedCodeSet ConvergentRealSeriesAtOneCodes).oracle := by
    have hm : ManyOneReducible (· ∈ haltingProblemNat)
        (· ∈ encodedCodeSet ConvergentRealSeriesAtOneCodes) := by
      refine ⟨fun n ↦ Encodable.encode (codeFlipR (Denumerable.ofNat (Nat.Partrec.Code × ℕ) n)),
        Primrec.encode.to_comp.comp (hFlipR_comp.comp (Computable.ofNat (Nat.Partrec.Code × ℕ))),
        fun n ↦ ?_⟩
      dsimp only
      let px := Denumerable.ofNat (Nat.Partrec.Code × ℕ) n
      rw [mem_haltingProblemNat_iff, mem_haltingProblem_iff, encode_mem_encodedCodeSet_iff,
        mem_convergentRealSeriesAtOneCodes_iff]
      refine ⟨fun hhalt ↦ ⟨flippedHaltingSeries px.1 px.2, hFlipR px,
          (realSeriesConvergesAtOne_flippedHaltingSeries_iff px.1 px.2).mpr hhalt⟩,
        fun ⟨a, ha, hconv⟩ ↦ ?_⟩
      rw [isRealSeriesCode_unique ha (hFlipR px)] at hconv
      exact (realSeriesConvergesAtOne_flippedHaltingSeries_iff px.1 px.2).mp hconv
    exact hm.turingReducible_oracle
  have hle_C1 : TuringReducible haltingProblemNat.oracle
      (encodedCodeSet ConvergentComplexSeriesAtOneCodes).oracle := by
    have hm : ManyOneReducible (· ∈ haltingProblemNat)
        (· ∈ encodedCodeSet ConvergentComplexSeriesAtOneCodes) := by
      refine ⟨fun n ↦ Encodable.encode (codeFlipC (Denumerable.ofNat (Nat.Partrec.Code × ℕ) n)),
        Primrec.encode.to_comp.comp (hFlipC_comp.comp (Computable.ofNat (Nat.Partrec.Code × ℕ))),
        fun n ↦ ?_⟩
      dsimp only
      let px := Denumerable.ofNat (Nat.Partrec.Code × ℕ) n
      rw [mem_haltingProblemNat_iff, mem_haltingProblem_iff, encode_mem_encodedCodeSet_iff,
        mem_convergentComplexSeriesAtOneCodes_iff]
      refine ⟨fun hhalt ↦ ⟨fun k ↦ (flippedHaltingSeries px.1 px.2 k : ℂ), hFlipC px,
          realSeriesConvergesAtOne_iff_powerSeriesConvergesAt_one.mp
            ((realSeriesConvergesAtOne_flippedHaltingSeries_iff px.1 px.2).mpr hhalt)⟩,
        fun ⟨a, ha, hconv⟩ ↦ ?_⟩
      rw [isComplexSeriesCode_unique ha (hFlipC px)] at hconv
      exact (realSeriesConvergesAtOne_flippedHaltingSeries_iff px.1 px.2).mp
        (realSeriesConvergesAtOne_iff_powerSeriesConvergesAt_one.mpr hconv)
    exact hm.turingReducible_oracle
  have hle_Nz : TuringReducible haltingProblemNat.oracle
      (encodedCodeSet ConvergentComplexSeriesNonzeroCodes).oracle :=
    turingReducible_haltingProblemNat_of_programDiverges_code hHaltC_comp fun px ↦ by
      rw [mem_convergentComplexSeriesNonzeroCodes_iff]
      refine ⟨fun hdiv ↦ ⟨haltingSeriesCoeff px.1 px.2, hHaltC px,
          (corollary1_converges_some_nonzero_iff_programDiverges px.1 px.2).mpr hdiv⟩,
        fun ⟨a, ha, hconv⟩ ↦ ?_⟩
      rw [isComplexSeriesCode_unique ha (hHaltC px)] at hconv
      exact (corollary1_converges_some_nonzero_iff_programDiverges px.1 px.2).mp hconv
  have hR1 := not_equiv_haltingProblem_of_sigma2_reducible (S := ConvergentRealSeriesAtOneCodes)
    ⟨codeR2, hcodeR2_comp, fun x ↦ (hspec2 x).1.trans (Iff.trans
      ⟨fun hconv ↦ ⟨_, hcodeR2 x, hconv⟩,
        fun ⟨_, ha', hconv⟩ ↦ by rwa [isRealSeriesCode_unique (hcodeR2 x) ha']⟩
      mem_convergentRealSeriesAtOneCodes_iff.symm)⟩
  have hC1 := not_equiv_haltingProblem_of_sigma2_reducible (S := ConvergentComplexSeriesAtOneCodes)
    ⟨codeC2, hcodeC2_comp, fun x ↦ (hspec2 x).2.1.trans (Iff.trans
      ⟨fun hconv ↦ ⟨_, hcodeC2 x, hconv⟩,
        fun ⟨_, ha', hconv⟩ ↦ by rwa [isComplexSeriesCode_unique (hcodeC2 x) ha']⟩
      mem_convergentComplexSeriesAtOneCodes_iff.symm)⟩
  have hNz := not_equiv_haltingProblem_of_sigma2_reducible
    (S := ConvergentComplexSeriesNonzeroCodes)
    ⟨codeC2, hcodeC2_comp, fun x ↦ (hspec2 x).2.2.1.trans (Iff.trans
      ⟨fun hconv ↦ ⟨_, hcodeC2 x, hconv⟩,
        fun ⟨_, ha', hconv⟩ ↦ by rwa [isComplexSeriesCode_unique (hcodeC2 x) ha']⟩
      mem_convergentComplexSeriesNonzeroCodes_iff.symm)⟩
  exact ⟨⟨hle_R1, hR1.1, hR1.2.2.2⟩, ⟨hle_C1, hC1.1, hC1.2.2.2⟩, ⟨hle_Nz, hNz.1, hNz.2.2.2⟩⟩

/-- **Strict Turing-Degree Separation for Everywhere-Convergent Series**:
`ConvergentComplexSeriesEverywhereCodes` strictly dominates the Halting Problem under Turing
reducibility and is not many-one equivalent to `HaltingProblem`. -/
theorem refute_theorem6_everywhere :
    TuringReducible haltingProblemNat.oracle
        (encodedCodeSet ConvergentComplexSeriesEverywhereCodes).oracle ∧
    ¬ TuringReducible (encodedCodeSet ConvergentComplexSeriesEverywhereCodes).oracle
        haltingProblemNat.oracle ∧
    ¬ ManyOneEquiv (· ∈ ConvergentComplexSeriesEverywhereCodes) (· ∈ HaltingProblem) := by
  obtain ⟨_, codeC2, _, _, hcodeC2_comp, _, hcodeC2, hspec2⟩ := exists_sigma2_series_reduction
  obtain ⟨codeHaltC, hHaltC_comp, hHaltC⟩ := exists_haltingSeriesComplexCode
  have hle : TuringReducible haltingProblemNat.oracle
      (encodedCodeSet ConvergentComplexSeriesEverywhereCodes).oracle :=
    turingReducible_haltingProblemNat_of_programDiverges_code hHaltC_comp fun px ↦ by
      rw [mem_convergentComplexSeriesEverywhereCodes_iff]
      refine ⟨fun hdiv ↦ ⟨haltingSeriesCoeff px.1 px.2, hHaltC px,
          fun z ↦ ((theorem3_nonhalting_sum_eq_zero_and_converges_everywhere hdiv).1 z).2⟩,
        fun ⟨_, ha, hall⟩ ↦ ?_⟩
      have h1 : PowerSeriesConvergesAt (haltingSeriesCoeff px.1 px.2) 1 := by
        rw [isComplexSeriesCode_unique (hHaltC px) ha]
        exact hall 1
      exact (corollary1_converges_at_one_iff_programDiverges px.1 px.2).mp h1
  have hnot := not_equiv_haltingProblem_of_sigma2_reducible
    (S := ConvergentComplexSeriesEverywhereCodes)
    ⟨codeC2, hcodeC2_comp, fun x ↦ (hspec2 x).2.2.2.trans (Iff.trans
      ⟨fun hall ↦ ⟨_, hcodeC2 x, hall⟩,
        fun ⟨_, ha', hall⟩ ↦ by rwa [isComplexSeriesCode_unique (hcodeC2 x) ha']⟩
      mem_convergentComplexSeriesEverywhereCodes_iff.symm)⟩
  exact ⟨hle, hnot.1, hnot.2.2.2⟩

/-! ### Sound & Independent Corollary 3 (Undecidability of Arbitrary Power Series Convergence) -/

private theorem computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {P : β → Prop} {f : α → β} (hP : ComputablePred P) (hf : Computable f) :
    ComputablePred (fun a ↦ P (f a)) := by
  obtain ⟨inst, hcomp⟩ := hP
  exact ⟨fun a ↦ inst (f a), hcomp.comp hf⟩

private theorem not_computablePred_of_programDiverges_reducible {P : Nat.Partrec.Code → Prop}
    {code : Nat.Partrec.Code × ℕ → Nat.Partrec.Code} (hcode_comp : Computable code)
    (hiff : ∀ px : Nat.Partrec.Code × ℕ, ProgramDiverges px.1 px.2 ↔ P (code px)) :
    ¬ ComputablePred P := by
  intro hcomp
  have heq : (fun px : Nat.Partrec.Code × ℕ ↦ ProgramDiverges px.1 px.2) =
      fun px ↦ P (code px) := funext fun px ↦ propext (hiff px)
  exact not_computablePred_programDiverges (heq ▸ computablePred_comp hcomp hcode_comp)

/-- **Corollary 3 (General Real $z = 1$ Form)** (`main.tex`, lines 383–385): no computable decision
procedure can decide convergence at $z = 1$ on all valid computable real power series codes.
Proved directly from Section 3 (independent of the refuted Theorems 4–6). -/
theorem corollary3_undecidable_arbitrary_real_series_at_one
    (P : Nat.Partrec.Code → Prop)
    (hP : ∀ (c : Nat.Partrec.Code) (a : ℕ → ℝ),
      IsRealSeriesCode c a → (P c ↔ RealSeriesConvergesAtOne a)) :
    ¬ ComputablePred P := by
  obtain ⟨code, hcode_comp, hcode⟩ := exists_haltingSeriesRealCode
  refine not_computablePred_of_programDiverges_reducible hcode_comp fun ⟨M, x⟩ ↦ ?_
  rw [hP (code (M, x)) _ (hcode (M, x)),
    realSeriesConvergesAtOne_iff_powerSeriesConvergesAt_one]
  have hcast : (fun n : ℕ ↦ ((haltingSeriesCoeffNat M x n : ℝ) : ℂ)) =
      haltingSeriesCoeff M x := funext fun n ↦ by simp [haltingSeriesCoeff_def]
  rw [hcast]
  exact (corollary1_converges_at_one_iff_programDiverges M x).symm

/-- **Corollary 3 (General Complex $z = 1$ Form)** (`main.tex`, lines 383–385): no computable
decision procedure can decide convergence at $z = 1$ on all valid computable complex power series
codes. Proved directly from Section 3 (independent of the refuted Theorems 4–6). -/
theorem corollary3_undecidable_arbitrary_complex_series_at_one
    (P : Nat.Partrec.Code → Prop)
    (hP : ∀ (c : Nat.Partrec.Code) (a : ℕ → ℂ),
      IsComplexSeriesCode c a → (P c ↔ PowerSeriesConvergesAt a 1)) :
    ¬ ComputablePred P := by
  obtain ⟨code, hcode_comp, hcode⟩ := exists_haltingSeriesComplexCode
  refine not_computablePred_of_programDiverges_reducible hcode_comp fun ⟨M, x⟩ ↦ ?_
  rw [hP (code (M, x)) _ (hcode (M, x))]
  exact (corollary1_converges_at_one_iff_programDiverges M x).symm

/-- **Corollary 3 (General Complex Nonzero-$z$ Form)** (`main.tex`, lines 383–385): no computable
decision procedure can decide convergence at some nonzero point $z \neq 0$ on all valid computable
complex power series codes. Proved directly from Section 3 (independent of the refuted
Theorems 4–6). -/
theorem corollary3_undecidable_arbitrary_complex_series_nonzero
    (P : Nat.Partrec.Code → Prop)
    (hP : ∀ (c : Nat.Partrec.Code) (a : ℕ → ℂ),
      IsComplexSeriesCode c a → (P c ↔ ∃ z : ℂ, z ≠ 0 ∧ PowerSeriesConvergesAt a z)) :
    ¬ ComputablePred P := by
  obtain ⟨code, hcode_comp, hcode⟩ := exists_haltingSeriesComplexCode
  refine not_computablePred_of_programDiverges_reducible hcode_comp fun ⟨M, x⟩ ↦ ?_
  rw [hP (code (M, x)) _ (hcode (M, x))]
  exact (corollary1_converges_some_nonzero_iff_programDiverges M x).symm

/-- **Corollary 3 (Canonical Real $z = 1$ Form)**: `ConvergentRealSeriesAtOneCodes` is
undecidable. -/
theorem corollary3_undecidable_convergentRealSeriesAtOneCodes :
    ¬ ComputablePred (· ∈ ConvergentRealSeriesAtOneCodes) :=
  corollary3_undecidable_arbitrary_real_series_at_one (· ∈ ConvergentRealSeriesAtOneCodes)
    fun _ _ hc ↦ by
      rw [mem_convergentRealSeriesAtOneCodes_iff]
      exact ⟨fun ⟨_, ha', hconv⟩ ↦ by rwa [isRealSeriesCode_unique hc ha'],
        fun hconv ↦ ⟨_, hc, hconv⟩⟩

/-- **Corollary 3 (Canonical Complex $z = 1$ Form)**: `ConvergentComplexSeriesAtOneCodes` is
undecidable. -/
theorem corollary3_undecidable_convergentComplexSeriesAtOneCodes :
    ¬ ComputablePred (· ∈ ConvergentComplexSeriesAtOneCodes) :=
  corollary3_undecidable_arbitrary_complex_series_at_one (· ∈ ConvergentComplexSeriesAtOneCodes)
    fun _ _ hc ↦ by
      rw [mem_convergentComplexSeriesAtOneCodes_iff]
      exact ⟨fun ⟨_, ha', hconv⟩ ↦ by rwa [isComplexSeriesCode_unique hc ha'],
        fun hconv ↦ ⟨_, hc, hconv⟩⟩

/-- **Corollary 3 (Canonical Complex Nonzero-$z$ Form)**: `ConvergentComplexSeriesNonzeroCodes` is
undecidable. -/
theorem corollary3_undecidable_convergentComplexSeriesNonzeroCodes :
    ¬ ComputablePred (· ∈ ConvergentComplexSeriesNonzeroCodes) :=
  corollary3_undecidable_arbitrary_complex_series_nonzero (· ∈ ConvergentComplexSeriesNonzeroCodes)
    fun _ _ hc ↦ by
      rw [mem_convergentComplexSeriesNonzeroCodes_iff]
      exact ⟨fun ⟨_, ha', hconv⟩ ↦ by rwa [isComplexSeriesCode_unique hc ha'],
        fun hconv ↦ ⟨_, hc, hconv⟩⟩

/-- **Corollary 3 (Canonical Complex Everywhere Form)**: `ConvergentComplexSeriesEverywhereCodes`
is undecidable. -/
theorem corollary3_undecidable_convergentComplexSeriesEverywhereCodes :
    ¬ ComputablePred (· ∈ ConvergentComplexSeriesEverywhereCodes) := by
  obtain ⟨code, hcode_comp, hcode⟩ := exists_haltingSeriesComplexCode
  refine not_computablePred_of_programDiverges_reducible hcode_comp fun ⟨M, x⟩ ↦ ?_
  rw [mem_convergentComplexSeriesEverywhereCodes_iff]
  refine ⟨fun hdiv ↦ ⟨_, hcode (M, x),
      fun z ↦ ((theorem3_nonhalting_sum_eq_zero_and_converges_everywhere hdiv).1 z).2⟩,
    fun ⟨_, ha', hall⟩ ↦ ?_⟩
  have h1 : PowerSeriesConvergesAt (haltingSeriesCoeff M x) 1 := by
    rw [isComplexSeriesCode_unique (hcode (M, x)) ha']
    exact hall 1
  exact (corollary1_converges_at_one_iff_programDiverges M x).mp h1

/-- **Standing-Hypothesis Non-Vacuity for Section 5**: each canonical convergence code set is
nonempty and omits genuine computable divergent power series codes. -/
theorem nonvacuity_section5_code_sets :
    ConvergentRealSeriesAtOneCodes.Nonempty ∧
    ConvergentComplexSeriesAtOneCodes.Nonempty ∧
    ConvergentComplexSeriesNonzeroCodes.Nonempty ∧
    ConvergentComplexSeriesEverywhereCodes.Nonempty ∧
    (∃ (c : Nat.Partrec.Code) (a : ℕ → ℝ),
      IsRealSeriesCode c a ∧ c ∉ ConvergentRealSeriesAtOneCodes) ∧
    (∃ (c : Nat.Partrec.Code) (a : ℕ → ℂ),
      IsComplexSeriesCode c a ∧ c ∉ ConvergentComplexSeriesAtOneCodes ∧
        c ∉ ConvergentComplexSeriesNonzeroCodes ∧
        c ∉ ConvergentComplexSeriesEverywhereCodes) := by
  obtain ⟨⟨cR1, aR1, hcR1, hconvR1⟩, ⟨cR2, aR2, hcR2, hdivR2⟩⟩ :=
    nonvacuity_section4_computable_real_series
  obtain ⟨codeC, _, hcodeC⟩ := exists_haltingSeriesComplexCode
  let P_halt : Nat.Partrec.Code := Nat.Partrec.Code.const 0
  have hP_halt : ProgramHalts P_halt 0 := programHalts_const 0 0
  obtain ⟨P_div, hP_div_all⟩ := exists_programDiverges_all
  have hP_div : ProgramDiverges P_div 0 := hP_div_all 0
  simp only [Set.Nonempty, mem_convergentRealSeriesAtOneCodes_iff,
    mem_convergentComplexSeriesAtOneCodes_iff, mem_convergentComplexSeriesNonzeroCodes_iff,
    mem_convergentComplexSeriesEverywhereCodes_iff]
  refine ⟨⟨cR1, aR1, hcR1, hconvR1⟩,
    ⟨codeC (P_div, 0), haltingSeriesCoeff P_div 0, hcodeC (P_div, 0),
      (corollary1_converges_at_one_iff_programDiverges P_div 0).mpr hP_div⟩,
    ⟨codeC (P_div, 0), haltingSeriesCoeff P_div 0, hcodeC (P_div, 0),
      (corollary1_converges_some_nonzero_iff_programDiverges P_div 0).mpr hP_div⟩,
    ⟨codeC (P_div, 0), haltingSeriesCoeff P_div 0, hcodeC (P_div, 0),
      fun z ↦ ((theorem3_nonhalting_sum_eq_zero_and_converges_everywhere hP_div).1 z).2⟩,
    ⟨cR2, aR2, hcR2, fun ⟨_, ha', hconv⟩ ↦
      hdivR2 (by rwa [isRealSeriesCode_unique hcR2 ha'])⟩,
    ⟨codeC (P_halt, 0), haltingSeriesCoeff P_halt 0, hcodeC (P_halt, 0), ?_, ?_, ?_⟩⟩
  · rintro ⟨a', ha', hconv⟩
    have h1 : PowerSeriesConvergesAt (haltingSeriesCoeff P_halt 0) 1 := by
      rwa [isComplexSeriesCode_unique (hcodeC (P_halt, 0)) ha']
    have hdiv := (corollary1_converges_at_one_iff_programDiverges P_halt 0).mp h1
    exact (programDiverges_iff_not_programHalts.mp hdiv) hP_halt
  · rintro ⟨a', ha', hconv⟩
    have h1 : ∃ z : ℂ, z ≠ 0 ∧ PowerSeriesConvergesAt (haltingSeriesCoeff P_halt 0) z := by
      rwa [isComplexSeriesCode_unique (hcodeC (P_halt, 0)) ha']
    have hdiv := (corollary1_converges_some_nonzero_iff_programDiverges P_halt 0).mp h1
    exact (programDiverges_iff_not_programHalts.mp hdiv) hP_halt
  · rintro ⟨a', ha', hall⟩
    have h1 : PowerSeriesConvergesAt (haltingSeriesCoeff P_halt 0) 1 := by
      rw [isComplexSeriesCode_unique (hcodeC (P_halt, 0)) ha']
      exact hall 1
    have hdiv := (corollary1_converges_at_one_iff_programDiverges P_halt 0).mp h1
    exact (programDiverges_iff_not_programHalts.mp hdiv) hP_halt

end Papers.arxiv_2509_16270

end
