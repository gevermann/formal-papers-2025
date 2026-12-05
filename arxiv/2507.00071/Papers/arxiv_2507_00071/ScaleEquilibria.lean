module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gómez Aíza, "The Ising model and
   random fields of scales", arXiv:2507.00071 (v1), https://arxiv.org/abs/2507.00071v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00071.InteractionTracks
public import Papers.arxiv_2507_00071.DedicatedControls

/-!
# Spin-Linear Equilibrium Limits and Single-Track Scale Case Studies

Formalization of `arXiv:2507.00071v1` (`RFS.tex`, §2.4, §3.2, `FigScaletor`, and §4 Examples 1–6,
lines 1821–2051), proved under standard Lean axioms:
- Metropolis-Hastings detailed balance (`§2.4`), including counterexamples for both the printed
  Metropolis-Hastings rule (`not_detailedBalance_metropolisAcceptPrinted`) and the printed Glauber
  rule on the 2D toric Ising grid (`not_detailedBalance_glauberAcceptPrinted_torus2D`), cumulative
  recursive-order index counts (`§3.2`), and the length-8 / length-6 `1±`-interpolation neighbors
  of the Ionian scale (`FigScaletor`).
- Zero-temperature and negative-temperature concentration limits (`β → +∞` and `β → -∞`) for
  spin-linear Hamiltonians, covering both unique Dirac ground states and degenerate uniform
  ground-state subspaces.
- Examples 1–6 (`ex:basic5`, `ex:balanceSingle`, `ex:basic5Comp`, `ex:Subspace`, `ex:Freeze`,
  `ex:modesSingle`), including the seven diatonic modes, the three size-7 whole-tone-5 mode
  orbits, the `12` length-6 scales with `< 6` modes, and the `351`-orbit transversal equilibrium.

## Source correspondence
- `RFS.tex`, §2.4 (L590–596), §3.2 (L730–734), `FigScaletor` (L230–234), and §4 Examples 1–6
  (L1821–2051).
-/

public section
namespace Papers.arxiv_2507_00071
open ProbabilityTheory

/-! ### Supplementary §2.4, §3.2, and §3.3 Checks -/

/-- Printed Metropolis-Hastings acceptance probability (`1` if `0 ≤ ΔE`, else `exp(β ΔE)`). -/
noncomputable def metropolisAcceptPrinted (β ΔE : ℝ) : ℝ :=
  if 0 ≤ ΔE then 1 else Real.exp (β * ΔE)

/-- Reversible Metropolis-Hastings acceptance probability for `boltzmannDist E β`. -/
noncomputable def metropolisAcceptReversible (β ΔE : ℝ) : ℝ :=
  if ΔE ≤ 0 then 1 else Real.exp (-β * ΔE)

/-- `metropolisAcceptReversible` satisfies detailed balance for `boltzmannDist E β`. -/
theorem detailedBalance_metropolisAcceptReversible {S : Type*} [Fintype S] [DecidableEq S]
    (E : (S → Bool) → ℝ) (β : ℝ) (x : S) (ω : S → Bool) :
    boltzmannDist E β ω * metropolisAcceptReversible β (deltaEnergy E x ω) =
      boltzmannDist E β (flipSite ω x) *
        metropolisAcceptReversible β (deltaEnergy E x (flipSite ω x)) := by
  rw [boltzmannDist_apply, boltzmannDist_apply, metropolisAcceptReversible,
    metropolisAcceptReversible, deltaEnergy_flipSite, deltaEnergy_def]
  set Δ : ℝ := E (flipSite ω x) - E ω
  rcases lt_trichotomy Δ 0 with hlt | heq | hgt
  · have h1 : Δ ≤ 0 := hlt.le
    have h2 : ¬ (-Δ ≤ 0) := by linarith
    simp only [h1, h2, ↓reduceIte, mul_one, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2; simp only [Δ]; ring
  · simp only [heq, le_refl, ↓reduceIte, neg_zero, mul_one, sub_eq_zero.mp heq]
  · have h1 : ¬ (Δ ≤ 0) := not_le.mpr hgt
    have h2 : -Δ ≤ 0 := by linarith
    simp only [h1, h2, ↓reduceIte, mul_one, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2; simp only [Δ]; ring

/-- `metropolisAcceptPrinted` satisfies detailed balance for `boltzmannDist (-E) β`. -/
theorem detailedBalance_metropolisAcceptPrinted_neg {S : Type*} [Fintype S] [DecidableEq S]
    (E : (S → Bool) → ℝ) (β : ℝ) (x : S) (ω : S → Bool) :
    boltzmannDist (-E) β ω * metropolisAcceptPrinted β (deltaEnergy E x ω) =
      boltzmannDist (-E) β (flipSite ω x) *
        metropolisAcceptPrinted β (deltaEnergy E x (flipSite ω x)) := by
  have hEq : ∀ ω', metropolisAcceptPrinted β (deltaEnergy E x ω') =
      metropolisAcceptReversible β (deltaEnergy (-E) x ω') := fun ω' ↦ by
    simp only [metropolisAcceptPrinted, metropolisAcceptReversible, deltaEnergy_def, Pi.neg_apply]
    have hneg : (-E (flipSite ω' x) - -E ω' ≤ 0) ↔ (0 ≤ E (flipSite ω' x) - E ω') :=
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    by_cases h : 0 ≤ E (flipSite ω' x) - E ω'
    · simp only [h, hneg.mpr h, ↓reduceIte]
    · simp only [h, mt hneg.mp h, ↓reduceIte]
      congr 1; ring
  rw [hEq ω, hEq (flipSite ω x)]
  exact detailedBalance_metropolisAcceptReversible (-E) β x ω

/-- `metropolisAcceptPrinted` violates detailed balance for `boltzmannDist E β` on `Unit → Bool`. -/
theorem not_detailedBalance_metropolisAcceptPrinted :
    let E : (Unit → Bool) → ℝ := fun ω ↦ if ω () then -1 else 1
    let ω : Unit → Bool := fun _ ↦ true
    boltzmannDist E 1 ω * metropolisAcceptPrinted 1 (deltaEnergy E () ω) ≠
      boltzmannDist E 1 (flipSite ω ()) *
        metropolisAcceptPrinted 1 (deltaEnergy E () (flipSite ω ())) := by
  intro E ω h
  have hZ : partitionFunction E 1 ≠ 0 := (partitionFunction_pos E 1).ne'
  have hdE : deltaEnergy E () ω = 2 := by simp [deltaEnergy_def, E, ω]; norm_num
  rw [boltzmannDist_apply, boltzmannDist_apply, deltaEnergy_flipSite, hdE,
    show E ω = -1 by simp [E, ω], show E (flipSite ω ()) = 1 by simp [E, ω],
    metropolisAcceptPrinted, metropolisAcceptPrinted] at h
  simp only [show (0 : ℝ) ≤ 2 by norm_num, ↓reduceIte,
    show ¬ (0 : ℝ) ≤ -2 by norm_num, mul_one, one_mul] at h
  rw [div_mul_eq_mul_div] at h
  have hd := (div_left_inj₀ hZ).mp h
  rw [show (-1 : ℝ) * -1 = 1 by norm_num] at hd
  have hlt : Real.exp (-1 + -2) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
  rw [Real.exp_add] at hlt
  linarith [hd]

private lemma card_isingNeighbors_fin2_zmod4 (x₀ : Fin 2 → ZMod 4) :
    (isingNeighbors x₀).card = 4 := by
  rw [isingNeighbors_def, Finset.card_image_of_injective _ (add_right_injective x₀),
    isingUnitOffsets_def, Finset.card_image_of_injective]
  · rfl
  · rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    by_cases hi : i₁ = i₂
    · subst hi
      have hv := congrFun h i₁
      simp only [Pi.single_eq_same] at hv
      have hne : (1 : ZMod 4) ≠ -1 := by decide
      cases b₁ <;> cases b₂ <;> simp_all
    · have hv := congrFun h i₁
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hi] at hv
      have h1 : (1 : ZMod 4) ≠ 0 := by decide
      have hm1 : (-1 : ZMod 4) ≠ 0 := by decide
      cases b₁ <;> simp_all

/-- Non-degenerate 2D toric Ising counterexample (`d = 2, n = 4, J = 1, h = 0`) to detailed
balance for `glauberAcceptPrinted` with `boltzmannDist`. -/
theorem not_detailedBalance_glauberAcceptPrinted_torus2D :
    let E := isingGridHamiltonian (d := 2) (n := 4) 1 0
    let x₀ : Fin 2 → ZMod 4 := 0
    let ω₀ : (Fin 2 → ZMod 4) → Bool := fun _ ↦ true
    boltzmannDist E 1 ω₀ * glauberAcceptPrinted 1 (deltaEnergy E x₀ ω₀) ≠
      boltzmannDist E 1 (flipSite ω₀ x₀) *
        glauberAcceptPrinted 1 (deltaEnergy E x₀ (flipSite ω₀ x₀)) := by
  intro E x₀ ω₀ h
  have hcard : (isingNeighbors x₀).card = 4 := card_isingNeighbors_fin2_zmod4 x₀
  have hsum : isingNeighborSpinSum x₀ ω₀ = 4 := by
    rw [isingNeighborSpinSum_def]
    simp only [ω₀, isingSpin_true, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_ofNat]
  have hdE : deltaEnergy E x₀ ω₀ = 16 := by
    change deltaEnergy (isingGridHamiltonian (d := 2) (n := 4) 1 0) x₀ ω₀ = 16
    rw [deltaEnergy_isingGridHamiltonian (by omega), hsum]
    simp only [ω₀, isingSpin_true]; norm_num
  have hZ : partitionFunction E 1 ≠ 0 := (partitionFunction_pos E 1).ne'
  rw [boltzmannDist_apply, boltzmannDist_apply, deltaEnergy_flipSite, hdE,
    glauberAcceptPrinted_def, glauberAcceptPrinted_def] at h
  have hE : E (flipSite ω₀ x₀) = E ω₀ + 16 := by
    have := deltaEnergy_def E x₀ ω₀; rw [hdE] at this; linarith
  have hd1 : 1 + Real.exp (-1 * 16) ≠ 0 := by positivity
  have hd2 : 1 + Real.exp (-1 * -16) ≠ 0 := by positivity
  field_simp [hZ, hd1, hd2] at h
  have hdiv := congrArg (· / Real.exp (-E ω₀)) h
  have hexp : ∀ a b : ℝ, Real.exp a / Real.exp b = Real.exp (a - b) :=
    fun a b ↦ (Real.exp_sub a b).symm
  rw [hE] at hdiv
  have hsimp : Real.exp (-E ω₀) * (1 + Real.exp 16) / Real.exp (-E ω₀) = 1 + Real.exp 16 := by
    rw [mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  have hsimp2 : (1 + Real.exp (-16)) * Real.exp (-(E ω₀ + 16)) / Real.exp (-E ω₀) =
      Real.exp (-16) + Real.exp (-32) := by
    rw [mul_div_assoc, hexp, show -(E ω₀ + 16) - -E ω₀ = -16 by ring,
      add_mul, one_mul, ← Real.exp_add]; norm_num
  rw [hsimp, hsimp2] at hdiv
  linarith [Real.exp_zero ▸ Real.exp_lt_exp.mpr (show (-16 : ℝ) < 0 by norm_num),
    Real.exp_lt_exp.mpr (show (-32 : ℝ) < 16 by norm_num)]

/-- Cumulative count of compositions of size `< n` (`1 ≤ n`) in the recursive order is
`2 ^ (n - 1) - 1`, placing `(n)` at 1-indexed position `2 ^ (n - 1)` and `(1, ..., 1)` at
`2 ^ n - 1`. -/
theorem sum_Ico_length_recursiveOrderList (n : ℕ) (hn : 1 ≤ n) :
    (Finset.Ico 1 n).sum (fun m ↦ (recursiveOrderList m).length) = 2 ^ (n - 1) - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih (by omega), length_recursiveOrderList]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    change 2 ^ k - 1 + 2 ^ k = 2 ^ (k + 1) - 1
    rw [pow_succ]; omega

/-- The Dominant Bebop scale `(2, 2, 1, 2, 2, 1, 1, 1)` in 12-TET (`FigScaletor`). -/
@[expose] def dominantBebopScale : Composition 12 :=
  ⟨[2, 2, 1, 2, 2, 1, 1, 1], by decide, by decide⟩

private lemma mem_pitchClassSet_iff {n : ℕ} {s : Composition n} {i : Fin (n - 1)} :
    i ∈ pitchClassSet s ↔ ∃ r : Fin s.length, (s.blocks.take r.1).sum = i.1 + 1 := by
  have hle : i ∈ pitchClassSet s ↔ ∃ r ≤ s.length, (s.blocks.take r).sum = i.1 + 1 := by
    rw [pitchClassSet_def]
    change i ∈ compositionAsSetEquiv n s.toCompositionAsSet ↔ _
    simp [compositionAsSetEquiv, CompositionAsSet.mem_boundaries_iff_exists_blocks_sum_take_eq,
      s.card_boundaries_eq_succ_length, s.toCompositionAsSet_blocks, Nat.add_comm]
  rw [hle]
  refine ⟨fun ⟨r, hr, hsum⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ⟨r.1, r.2.le, hr⟩⟩
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  · have : (s.blocks.take s.length).sum = n := s.sizeUpTo_length; have := i.2; omega
  · exact ⟨⟨r, hlt⟩, hsum⟩

private lemma pitchClassSet_ionianScale :
    pitchClassSet ionianScale =
      {⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩,
        ⟨10, by omega⟩} := by
  ext i
  rw [mem_pitchClassSet_iff]
  change (∃ r : Fin 7, ([2, 2, 1, 2, 2, 2, 1].take r.1).sum = i.1 + 1) ↔ _
  fin_cases i <;> decide

/-- Under `FigScaletor` (`L230-234`), the `5` length-8 scales obtained by adding one pitch class
to `ionianScale` (its `1⁻`-neighbors under `L922`, or `interpRegion {1} ∅` anchor neighborhood)
include `dominantBebopScale`. -/
theorem dominantBebopScale_mem_and_card_interpMinusNeighbors_ionian :
    dominantBebopScale ∈ interpMinusNeighbors Finset.univ 1 ionianScale ∧
      (interpMinusNeighbors Finset.univ 1 ionianScale).card = 5 := by
  have hp : ∀ s : Composition 12,
      s ∈ interpMinusNeighbors Finset.univ 1 ionianScale ↔
        ∃ i ∈ (pitchClassSet ionianScale)ᶜ,
          pitchClassSet s = insert i (pitchClassSet ionianScale) := fun s ↦ by
    rw [mem_interpMinusNeighbors, iff_true_intro (Finset.mem_univ s), true_and,
      interpStepMinus_iff, interpStepPlus_iff]
    constructor
    · rintro ⟨_, hsub, hlen⟩
      have hlen_i : ionianScale.length = 7 := rfl
      have hdiff : (pitchClassSet s \ pitchClassSet ionianScale).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_pitchClassSet (by omega),
          card_pitchClassSet (by omega), hlen, hlen_i]
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hdiff
      obtain ⟨his, hi0⟩ := Finset.mem_sdiff.mp (hi ▸ Finset.mem_singleton_self i)
      refine ⟨i, Finset.mem_compl.mpr hi0, ?_⟩
      ext j; simp only [Finset.mem_insert]
      by_cases hj : j = i
      · simp [hj, his]
      · exact ⟨fun hjs ↦ .inr (by
          by_contra hj0
          exact hj (Finset.mem_singleton.mp (hi ▸ Finset.mem_sdiff.mpr ⟨hjs, hj0⟩))),
          fun h ↦ h.elim (fun heq ↦ heq ▸ his) (fun hji ↦ hsub hji)⟩
    · rintro ⟨i, hi, hins⟩
      have hcard : (pitchClassSet s).card = (pitchClassSet ionianScale).card + 1 := by
        rw [hins, Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]
      rw [card_pitchClassSet (by omega), card_pitchClassSet (by omega)] at hcard
      have hlen_pos : 0 < s.length := s.length_pos_iff.mpr (by omega)
      have hlen_i : ionianScale.length = 7 := rfl
      exact ⟨le_rfl, hins ▸ Finset.subset_insert _ _, by omega⟩
  have hdb : pitchClassSet dominantBebopScale =
      insert ⟨9, by omega⟩ (pitchClassSet ionianScale) := by
    rw [pitchClassSet_ionianScale]
    ext i; rw [mem_pitchClassSet_iff]
    change (∃ r : Fin 8, ([2, 2, 1, 2, 2, 1, 1, 1].take r.1).sum = i.1 + 1) ↔ _
    fin_cases i <;> decide
  have hmem : dominantBebopScale ∈ interpMinusNeighbors Finset.univ 1 ionianScale := by
    rw [hp]
    refine ⟨⟨9, by omega⟩, ?_, hdb⟩
    rw [Finset.mem_compl, pitchClassSet_ionianScale]; decide
  refine ⟨hmem, ?_⟩
  have hbij : (interpMinusNeighbors Finset.univ 1 ionianScale).card =
      (pitchClassSet ionianScale)ᶜ.card := by
    refine Finset.card_bij
      (fun s _ ↦ (pitchClassSet s \ pitchClassSet ionianScale).toList.headD 0)
      (fun s hs ↦ by
        obtain ⟨i, hi, hins⟩ := (hp s).mp hs
        have hdiff : pitchClassSet s \ pitchClassSet ionianScale = {i} := by
          rw [hins, Finset.insert_sdiff_cancel (Finset.mem_compl.mp hi)]
        simpa [hdiff] using hi)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        obtain ⟨i₁, hi₁, hins₁⟩ := (hp s₁).mp hs₁
        obtain ⟨i₂, hi₂, hins₂⟩ := (hp s₂).mp hs₂
        have hd1 : pitchClassSet s₁ \ pitchClassSet ionianScale = {i₁} := by
          rw [hins₁, Finset.insert_sdiff_cancel (Finset.mem_compl.mp hi₁)]
        have hd2 : pitchClassSet s₂ \ pitchClassSet ionianScale = {i₂} := by
          rw [hins₂, Finset.insert_sdiff_cancel (Finset.mem_compl.mp hi₂)]
        simp only [hd1, hd2, Finset.toList_singleton, List.headD_cons] at heq
        apply (compHypercubeEquiv 12 (by omega)).injective
        funext j; simp only [compHypercubeEquiv_apply, hins₁, hins₂, heq])
      (fun i hi ↦ by
        let f : Fin 11 → Bool := fun j ↦ decide (j ∈ insert i (pitchClassSet ionianScale))
        let s := (compHypercubeEquiv 12 (by omega)).symm f
        have hs_pcs : pitchClassSet s = insert i (pitchClassSet ionianScale) := by
          ext j
          have h := congrFun ((compHypercubeEquiv 12 (by omega)).apply_symm_apply f) j
          rw [compHypercubeEquiv_apply] at h
          exact decide_eq_decide.mp h
        have hs_mem : s ∈ interpMinusNeighbors Finset.univ 1 ionianScale :=
          (hp s).mpr ⟨i, hi, hs_pcs⟩
        have hdiff : pitchClassSet s \ pitchClassSet ionianScale = {i} := by
          rw [hs_pcs, Finset.insert_sdiff_cancel (Finset.mem_compl.mp hi)]
        refine ⟨s, hs_mem, by simp [hdiff]⟩)
  rw [hbij, pitchClassSet_ionianScale]; decide

/-- Under the directed convention `L922`, `ionianScale` has `6` out-neighbors in `𝔉^{1+}`
(the `6` length-6 sub-scales obtained by deleting one non-tonal pitch class). -/
theorem card_interpPlusNeighbors_ionian :
    (interpPlusNeighbors Finset.univ 1 ionianScale).card = 6 := by
  have hp : ∀ s : Composition 12,
      s ∈ interpPlusNeighbors Finset.univ 1 ionianScale ↔
        ∃ i ∈ pitchClassSet ionianScale,
          pitchClassSet s = (pitchClassSet ionianScale).erase i := fun s ↦ by
    rw [mem_interpPlusNeighbors, iff_true_intro (Finset.mem_univ s), true_and, interpStepPlus_iff]
    constructor
    · rintro ⟨_, hsub, hlen⟩
      have hdiff : (pitchClassSet ionianScale \ pitchClassSet s).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_pitchClassSet (by omega),
          card_pitchClassSet (by omega), hlen]
        have : 0 < s.length := s.length_pos_iff.mpr (by omega)
        omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hdiff
      obtain ⟨hii, his⟩ := Finset.mem_sdiff.mp (hi ▸ Finset.mem_singleton_self i)
      refine ⟨i, hii, ?_⟩
      ext j; rw [Finset.mem_erase]
      by_cases hj : j = i
      · simp [hj, his]
      · exact ⟨fun hjs ↦ ⟨hj, hsub hjs⟩, fun ⟨_, hji⟩ ↦ by
          by_contra hjs
          exact hj (Finset.mem_singleton.mp (hi ▸ Finset.mem_sdiff.mpr ⟨hji, hjs⟩))⟩
    · rintro ⟨i, hi, hers⟩
      have hcard : (pitchClassSet s).card + 1 = (pitchClassSet ionianScale).card := by
        rw [hers, Finset.card_erase_add_one hi]
      rw [card_pitchClassSet (by omega), card_pitchClassSet (by omega)] at hcard
      have hlen_pos : 0 < s.length := s.length_pos_iff.mpr (by omega)
      have hlen_i : ionianScale.length = 7 := rfl
      exact ⟨le_rfl, hers ▸ Finset.erase_subset _ _, by omega⟩
  have hbij : (interpPlusNeighbors Finset.univ 1 ionianScale).card =
      (pitchClassSet ionianScale).card := by
    refine Finset.card_bij
      (fun s _ ↦ (pitchClassSet ionianScale \ pitchClassSet s).toList.headD 0)
      (fun s hs ↦ by
        obtain ⟨i, hi, hers⟩ := (hp s).mp hs
        have hdiff : pitchClassSet ionianScale \ pitchClassSet s = {i} := by
          rw [hers, Finset.sdiff_erase_self hi]
        simpa [hdiff] using hi)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        obtain ⟨i₁, hi₁, hers₁⟩ := (hp s₁).mp hs₁
        obtain ⟨i₂, hi₂, hers₂⟩ := (hp s₂).mp hs₂
        have hd1 : pitchClassSet ionianScale \ pitchClassSet s₁ = {i₁} := by
          rw [hers₁, Finset.sdiff_erase_self hi₁]
        have hd2 : pitchClassSet ionianScale \ pitchClassSet s₂ = {i₂} := by
          rw [hers₂, Finset.sdiff_erase_self hi₂]
        simp only [hd1, hd2, Finset.toList_singleton, List.headD_cons] at heq
        apply (compHypercubeEquiv 12 (by omega)).injective
        funext j; simp only [compHypercubeEquiv_apply, hers₁, hers₂, heq])
      (fun i hi ↦ by
        let f : Fin 11 → Bool := fun j ↦ decide (j ∈ (pitchClassSet ionianScale).erase i)
        let s := (compHypercubeEquiv 12 (by omega)).symm f
        have hs_pcs : pitchClassSet s = (pitchClassSet ionianScale).erase i := by
          ext j
          have h := congrFun ((compHypercubeEquiv 12 (by omega)).apply_symm_apply f) j
          rw [compHypercubeEquiv_apply] at h
          exact decide_eq_decide.mp h
        have hs_mem : s ∈ interpPlusNeighbors Finset.univ 1 ionianScale :=
          (hp s).mpr ⟨i, hi, hs_pcs⟩
        have hdiff : pitchClassSet ionianScale \ pitchClassSet s = {i} := by
          rw [hs_pcs, Finset.sdiff_erase_self hi]
        refine ⟨s, hs_mem, by simp [hdiff]⟩)
  rw [hbij, pitchClassSet_ionianScale]; decide

/-! ### Spin-Linear Equilibrium Limits (Unique and Degenerate) -/

/-- Spin-linear Hamiltonian `E(ω) = ∑ s : X, isingSpin (ω s) * w s`. -/
def spinLinearEnergy {X : Type*} [Fintype X] (w : X → ℝ) (ω : X → Bool) : ℝ :=
  ∑ s : X, isingSpin (ω s) * w s
/-- Unapplied definition of `spinLinearEnergy`. -/
theorem spinLinearEnergy_def {X : Type*} [Fintype X] (w : X → ℝ) (ω : X → Bool) :
    spinLinearEnergy w ω = ∑ s : X, isingSpin (ω s) * w s := by rfl

/-- Upper bound `spinLinearEnergy w ω ≤ ∑ s, |w s|`, attained iff `ω` agrees with `sign w` on all
sites with `w s ≠ 0`. -/
theorem spinLinearEnergy_le_sum_abs {X : Type*} [Fintype X] (w : X → ℝ) (ω : X → Bool) :
    spinLinearEnergy w ω ≤ ∑ s : X, |w s| := by
  refine Finset.sum_le_sum fun s _ ↦ ?_
  cases ω s <;> [simpa [isingSpin_false] using neg_le_abs (w s);
    simpa [isingSpin_true] using le_abs_self (w s)]

/-- Characterization of global maximizers of `spinLinearEnergy w`. -/
theorem spinLinearEnergy_eq_sum_abs_iff {X : Type*} [Fintype X] (w : X → ℝ) (ω : X → Bool) :
    spinLinearEnergy w ω = ∑ s : X, |w s| ↔
      ∀ s : X, (0 < w s → ω s = true) ∧ (w s < 0 → ω s = false) := by
  have hle : ∀ s : X, isingSpin (ω s) * w s ≤ |w s| := fun s ↦ by
    cases ω s <;> [simpa [isingSpin_false] using neg_le_abs (w s);
      simpa [isingSpin_true] using le_abs_self (w s)]
  rw [spinLinearEnergy_def, Finset.sum_eq_sum_iff_of_le (fun s _ ↦ hle s)]
  refine ⟨fun h s ↦ ?_, fun h s _ ↦ ?_⟩
  · have hs := h s (Finset.mem_univ s)
    constructor
    · intro hpos
      cases hb : ω s
      · rw [hb, isingSpin_false, abs_of_pos hpos] at hs; linarith
      · rfl
    · intro hneg
      cases hb : ω s
      · rfl
      · rw [hb, isingSpin_true, abs_of_neg hneg] at hs; linarith
  · rcases lt_trichotomy (w s) 0 with hneg | h0 | hpos
    · rw [(h s).2 hneg, isingSpin_false, abs_of_neg hneg]; ring
    · simp [h0]
    · rw [(h s).1 hpos, isingSpin_true, abs_of_pos hpos]; ring

/-- When `w s ≠ 0` everywhere, the unique sign configuration `ω₀` matching `w` strictly maximizes
`spinLinearEnergy w`. -/
theorem spinLinearEnergy_lt_of_ne {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ s, w s ≠ 0)
    {ω₀ : X → Bool} (hω₀ : ∀ s, (0 < w s → ω₀ s = true) ∧ (w s < 0 → ω₀ s = false))
    (ω : X → Bool) (hne : ω ≠ ω₀) :
    spinLinearEnergy w ω < spinLinearEnergy w ω₀ := by
  have hmax : spinLinearEnergy w ω₀ = ∑ s : X, |w s| :=
    (spinLinearEnergy_eq_sum_abs_iff w ω₀).mpr hω₀
  rw [hmax]
  refine lt_of_le_of_ne (spinLinearEnergy_le_sum_abs w ω) fun heq ↦ hne (funext fun s ↦ ?_)
  have hcond := (spinLinearEnergy_eq_sum_abs_iff w ω).mp heq s
  rcases lt_or_gt_of_ne (hw s) with hn | hp
  · rw [hcond.2 hn, (hω₀ s).2 hn]
  · rw [hcond.1 hp, (hω₀ s).1 hp]

/-- Zero-temperature concentration (`β → +∞`) for `boltzmannDist (-spinLinearEnergy w) β`
when `w s ≠ 0` everywhere. -/
theorem tendsto_boltzmannDist_neg_spinLinearEnergy_atTop {X : Type*} [Fintype X] [DecidableEq X]
    (w : X → ℝ) (hw : ∀ s, w s ≠ 0) {ω₀ : X → Bool}
    (hω₀ : ∀ s, (0 < w s → ω₀ s = true) ∧ (w s < 0 → ω₀ s = false)) (ω : X → Bool) :
    Filter.Tendsto (fun β ↦ boltzmannDist (-spinLinearEnergy w) β ω) Filter.atTop
      (nhds (if ω = ω₀ then 1 else 0)) :=
  tendsto_boltzmannDist_neg_atTop_of_unique_max (spinLinearEnergy w)
    (spinLinearEnergy_lt_of_ne w hw hω₀) ω

/-- Negative-temperature concentration (`β → -∞`) for `boltzmannDist (-spinLinearEnergy w) β`
when `w s ≠ 0` everywhere. -/
theorem tendsto_boltzmannDist_neg_spinLinearEnergy_atBot {X : Type*} [Fintype X] [DecidableEq X]
    (w : X → ℝ) (hw : ∀ s, w s ≠ 0) {ω₀ : X → Bool}
    (hω₀ : ∀ s, (w s < 0 → ω₀ s = true) ∧ (0 < w s → ω₀ s = false)) (ω : X → Bool) :
    Filter.Tendsto (fun β ↦ boltzmannDist (-spinLinearEnergy w) β ω) Filter.atBot
      (nhds (if ω = ω₀ then 1 else 0)) := by
  refine tendsto_boltzmannDist_neg_atBot_of_unique_min (spinLinearEnergy w) (fun ω' hne ↦ ?_) ω
  have hlt := spinLinearEnergy_lt_of_ne (-w) (fun s ↦ neg_ne_zero.mpr (hw s))
    (fun s ↦ ⟨fun hp ↦ (hω₀ s).1 (neg_pos.mp hp), fun hn ↦ (hω₀ s).2 (neg_lt_zero.mp hn)⟩)
    ω' hne
  have hE1 : spinLinearEnergy (-w) ω' = -spinLinearEnergy w ω' := by
    simp [spinLinearEnergy_def, Finset.sum_neg_distrib]
  have hE2 : spinLinearEnergy (-w) ω₀ = -spinLinearEnergy w ω₀ := by
    simp [spinLinearEnergy_def, Finset.sum_neg_distrib]
  linarith

private lemma boltzmannDist_add_const {Ω : Type*} [Fintype Ω] (E : Ω → ℝ) (c β : ℝ) (ω : Ω) :
    boltzmannDist (fun ω' ↦ E ω' + c) β ω = boltzmannDist E β ω := by
  rw [boltzmannDist_apply, boltzmannDist_apply, partitionFunction_def, partitionFunction_def]
  have h : ∀ ω' : Ω, Real.exp (-β * (E ω' + c)) = Real.exp (-β * E ω') * Real.exp (-β * c) :=
    fun ω' ↦ by rw [mul_add, Real.exp_add]
  simp_rw [h, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos _).ne'

private lemma boltzmannDist_neg_latticeLinearEnergy_eq {X : Type*} [Fintype X] [DecidableEq X]
    (w : X → ℝ) (β : ℝ) (ω : X → Bool) :
    boltzmannDist (-(fun ω' : X → Bool ↦ ∑ s : X, iverson (ω' s = true) * w s)) β ω =
      boltzmannDist (-spinLinearEnergy (fun s ↦ w s / 2)) β ω := by
  have hiv : ∀ b : Bool, iverson (b = true) = (1 + isingSpin b) / 2 := by
    intro b; cases b <;> norm_num [iverson_def, isingSpin_def]
  have hEq : -(fun ω' : X → Bool ↦ ∑ s : X, iverson (ω' s = true) * w s) =
      fun ω' ↦ (-spinLinearEnergy (fun s ↦ w s / 2)) ω' + (-(∑ s : X, w s) / 2) := by
    ext ω'
    simp only [Pi.neg_apply, spinLinearEnergy_def]
    have hsum : (∑ s : X, iverson (ω' s = true) * w s) =
        (∑ s : X, isingSpin (ω' s) * (w s / 2)) + (∑ s : X, w s) / 2 := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hiv (ω' s)]
      ring
    linarith
  rw [hEq, boltzmannDist_add_const]

private lemma tendsto_boltzmannDist_neg_latticeLinearEnergy_atTop {X : Type*} [Fintype X]
    [DecidableEq X] (w : X → ℝ) (hw : ∀ s, w s ≠ 0) {ω₀ : X → Bool}
    (hω₀ : ∀ s, (0 < w s → ω₀ s = true) ∧ (w s < 0 → ω₀ s = false)) (ω : X → Bool) :
    Filter.Tendsto
      (fun β ↦ boltzmannDist
        (-(fun ω' : X → Bool ↦ ∑ s : X, iverson (ω' s = true) * w s)) β ω)
      Filter.atTop (nhds (if ω = ω₀ then 1 else 0)) := by
  simp_rw [boltzmannDist_neg_latticeLinearEnergy_eq w]
  exact tendsto_boltzmannDist_neg_spinLinearEnergy_atTop (fun s ↦ w s / 2)
    (fun s ↦ div_ne_zero (hw s) two_ne_zero)
    (fun s ↦ ⟨fun hp ↦ (hω₀ s).1 (by linarith), fun hn ↦ (hω₀ s).2 (by linarith)⟩) ω

private lemma tendsto_boltzmannDist_neg_latticeLinearEnergy_atBot {X : Type*} [Fintype X]
    [DecidableEq X] (w : X → ℝ) (hw : ∀ s, w s ≠ 0) {ω₀ : X → Bool}
    (hω₀ : ∀ s, (w s < 0 → ω₀ s = true) ∧ (0 < w s → ω₀ s = false)) (ω : X → Bool) :
    Filter.Tendsto
      (fun β ↦ boltzmannDist
        (-(fun ω' : X → Bool ↦ ∑ s : X, iverson (ω' s = true) * w s)) β ω)
      Filter.atBot (nhds (if ω = ω₀ then 1 else 0)) := by
  simp_rw [boltzmannDist_neg_latticeLinearEnergy_eq w]
  exact tendsto_boltzmannDist_neg_spinLinearEnergy_atBot (fun s ↦ w s / 2)
    (fun s ↦ div_ne_zero (hw s) two_ne_zero)
    (fun s ↦ ⟨fun hn ↦ (hω₀ s).1 (by linarith), fun hp ↦ (hω₀ s).2 (by linarith)⟩) ω

/-- General degenerate zero-temperature limit (`β → +∞`) of `boltzmannDist E β` onto the uniform
distribution over global energy minimizers `E = inf' E`. -/
theorem tendsto_boltzmannDist_atTop_of_set {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (E : Ω → ℝ) (ω : Ω) :
    let m : ℝ := (Finset.univ : Finset Ω).inf' Finset.univ_nonempty E
    Filter.Tendsto (fun β ↦ boltzmannDist E β ω) Filter.atTop
      (nhds (if E ω = m then (Set.ncard {ω' : Ω | E ω' = m} : ℝ)⁻¹ else 0)) := by
  intro m
  have hs : (Finset.univ : Finset Ω).Nonempty := Finset.univ_nonempty
  have hc : ∀ β, (Finset.univ : Finset Ω).softmax (fun j ↦ -(β * E j)) ω = boltzmannDist E β ω :=
    fun β ↦ by rw [boltzmannDist_eq_softmax]; congr 1; ext; ring
  have hset : {j ∈ ((Finset.univ : Finset Ω) : Set Ω) | E j = m} = {ω' : Ω | E ω' = m} := by
    ext j; simp [m]
  by_cases hω : E ω = m
  · simp only [hω, ↓reduceIte]
    have h := Finset.tendsto_softmax_neg_mul_atTop_of_eq_inf' hs E hω
    rw [hset] at h; exact h.congr hc
  · simp only [hω, ↓reduceIte]
    have hgt : m < E ω := lt_of_le_of_ne (Finset.inf'_le E (Finset.mem_univ ω)) (Ne.symm hω)
    exact (Finset.tendsto_softmax_neg_mul_atTop_of_gt hs E hgt).congr hc

/-- General degenerate `β → +∞` concentration for `boltzmannDist (-spinLinearEnergy w) β` onto
the uniform distribution over all configurations matching `w` on its nonzero support. -/
theorem tendsto_boltzmannDist_neg_spinLinearEnergy_degenerate_atTop {X : Type*} [Fintype X]
    [DecidableEq X] (w : X → ℝ) (ω : X → Bool) :
    let zeroCount : ℕ := (Finset.univ.filter fun s : X ↦ w s = 0).card
    Filter.Tendsto (fun β ↦ boltzmannDist (-spinLinearEnergy w) β ω) Filter.atTop
      (nhds (if ∀ s : X, (0 < w s → ω s = true) ∧ (w s < 0 → ω s = false)
        then ((2 ^ zeroCount : ℕ) : ℝ)⁻¹ else 0)) := by
  classical
  intro zeroCount
  let H : (X → Bool) → ℝ := -spinLinearEnergy w
  let ω₀ : X → Bool := fun s ↦ decide (0 < w s)
  have hω₀_max : spinLinearEnergy w ω₀ = ∑ s : X, |w s| :=
    (spinLinearEnergy_eq_sum_abs_iff w ω₀).mpr fun s ↦
      ⟨fun hp ↦ decide_eq_true hp, fun hn ↦ decide_eq_false (not_lt_of_gt hn)⟩
  have hinf : (Finset.univ : Finset (X → Bool)).inf' Finset.univ_nonempty H =
      -∑ s : X, |w s| := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun ω' _ ↦ ?_)
    · rw [← hω₀_max]; exact Finset.inf'_le H (Finset.mem_univ ω₀)
    · simp only [H, Pi.neg_apply, neg_le_neg_iff]; exact spinLinearEnergy_le_sum_abs w ω'
  have heq_iff : ∀ ω' : X → Bool,
      H ω' = (Finset.univ : Finset (X → Bool)).inf' Finset.univ_nonempty H ↔
        ∀ s : X, (0 < w s → ω' s = true) ∧ (w s < 0 → ω' s = false) := fun ω' ↦ by
    rw [hinf]; simp only [H, Pi.neg_apply, neg_inj, spinLinearEnergy_eq_sum_abs_iff]
  let Z := {s : X // w s = 0}
  have hZ_card : Fintype.card Z = zeroCount := Fintype.card_subtype (fun s : X ↦ w s = 0)
  let G := {ω' : X → Bool | ∀ s : X, (0 < w s → ω' s = true) ∧ (w s < 0 → ω' s = false)}
  have hG_ncard : Set.ncard G = 2 ^ zeroCount := by
    rw [Set.ncard_eq_toFinset_card' G]
    have hbij : G.toFinset.card = Fintype.card (Z → Bool) := by
      refine Finset.card_bij (fun ω' _ z ↦ ω' z.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun ω₁ h₁ ω₂ h₂ heq ↦ funext fun s ↦ ?_)
        (fun f _ ↦ ⟨fun s ↦ if h : w s = 0 then f ⟨s, h⟩ else decide (0 < w s), ?_, by
          ext z; simp [z.2]⟩)
      · have hG₁ := (Set.mem_toFinset.mp h₁) s; have hG₂ := (Set.mem_toFinset.mp h₂) s
        rcases lt_trichotomy (w s) 0 with hn | h0 | hp
        · rw [hG₁.2 hn, hG₂.2 hn]
        · exact congrFun heq ⟨s, h0⟩
        · rw [hG₁.1 hp, hG₂.1 hp]
      · simp only [Set.mem_toFinset, G, Set.mem_ofPred_eq]
        intro s; refine ⟨fun hp ↦ ?_, fun hn ↦ ?_⟩
        · have hne : w s ≠ 0 := hp.ne'; simp [hne, hp]
        · have hne : w s ≠ 0 := hn.ne; simp [hne, not_lt_of_gt hn]
    rw [hbij, Fintype.card_fun, Fintype.card_bool, hZ_card]
  have hset : {ω' : X → Bool | H ω' = (Finset.univ : Finset (X → Bool)).inf'
      Finset.univ_nonempty H} = G := by ext ω'; exact heq_iff ω'
  have ht := tendsto_boltzmannDist_atTop_of_set H ω
  dsimp only at ht
  rw [hset, hG_ncard] at ht
  simp only [heq_iff ω] at ht
  exact ht

/-! ### Examples 1 & 2: Single Interval and Balance Tracks (`ex:basic5`, `ex:balanceSingle`) -/

/-- The Dorian mode `(2, 1, 2, 2, 2, 1, 2)` in 12-TET (`FigScale`). -/
def dorianScale : Composition 12 := ⟨[2, 1, 2, 2, 2, 1, 2], by decide, by decide⟩
/-- The Phrygian mode `(1, 2, 2, 2, 1, 2, 2)` in 12-TET (`FigScale`). -/
def phrygianScale : Composition 12 := ⟨[1, 2, 2, 2, 1, 2, 2], by decide, by decide⟩
/-- The Lydian mode `(2, 2, 2, 1, 2, 2, 1)` in 12-TET (`FigScale`). -/
def lydianScale : Composition 12 := ⟨[2, 2, 2, 1, 2, 2, 1], by decide, by decide⟩
/-- The Mixolydian mode `(2, 2, 1, 2, 2, 1, 2)` in 12-TET (`FigScale`). -/
def mixolydianScale : Composition 12 := ⟨[2, 2, 1, 2, 2, 1, 2], by decide, by decide⟩
/-- The Aeolian mode `(2, 1, 2, 2, 1, 2, 2)` in 12-TET (`FigScale`). -/
def aeolianScale : Composition 12 := ⟨[2, 1, 2, 2, 1, 2, 2], by decide, by decide⟩
/-- The Locrian mode `(1, 2, 2, 1, 2, 2, 2)` in 12-TET (`FigScale`). -/
def locrianScale : Composition 12 := ⟨[1, 2, 2, 1, 2, 2, 2], by decide, by decide⟩

/-- All seven diatonic modes belong to `modeOrbit ionianScale` and exhaust its `7` elements. -/
theorem ionian_modes_mem_and_card :
    ionianScale ∈ modeOrbit ionianScale ∧ dorianScale ∈ modeOrbit ionianScale ∧
    phrygianScale ∈ modeOrbit ionianScale ∧ lydianScale ∈ modeOrbit ionianScale ∧
    mixolydianScale ∈ modeOrbit ionianScale ∧ aeolianScale ∈ modeOrbit ionianScale ∧
    locrianScale ∈ modeOrbit ionianScale ∧ (modeOrbit ionianScale).card = 7 := by
  have hi : ionianScale ∈ modeOrbit ionianScale := self_mem_modeOrbit ionianScale
  have hd : dorianScale ∈ modeOrbit ionianScale := mem_modeOrbit_iff_exists_nat.mpr
    ⟨1, Composition.ext (by rw [iterate_cyclicShift_blocks]; decide)⟩
  have hp : phrygianScale ∈ modeOrbit ionianScale := mem_modeOrbit_iff_exists_nat.mpr
    ⟨2, Composition.ext (by rw [iterate_cyclicShift_blocks]; decide)⟩
  have hl : lydianScale ∈ modeOrbit ionianScale := mem_modeOrbit_iff_exists_nat.mpr
    ⟨3, Composition.ext (by rw [iterate_cyclicShift_blocks]; decide)⟩
  have hm : mixolydianScale ∈ modeOrbit ionianScale := mem_modeOrbit_iff_exists_nat.mpr
    ⟨4, Composition.ext (by rw [iterate_cyclicShift_blocks]; decide)⟩
  have ha : aeolianScale ∈ modeOrbit ionianScale := mem_modeOrbit_iff_exists_nat.mpr
    ⟨5, Composition.ext (by rw [iterate_cyclicShift_blocks]; decide)⟩
  have hlo : locrianScale ∈ modeOrbit ionianScale := mem_modeOrbit_iff_exists_nat.mpr
    ⟨6, Composition.ext (by rw [iterate_cyclicShift_blocks]; decide)⟩
  have hcard : (modeOrbit ionianScale).card = 7 := by
    rw [modeOrbit_def, ← Finset.card_image_of_injective _ (fun _ _ h ↦ Composition.ext h),
      Finset.image_image]
    rw [congrArg Finset.card (Finset.ext fun l ↦ by simp [iterate_cyclicShift_blocks] :
      (Finset.range (max ionianScale.length 1)).image
        (Composition.blocks ∘ fun m ↦ (cyclicShift^[m]) ionianScale) =
      (Finset.range (max ionianScale.length 1)).image (fun m ↦ ionianScale.blocks.rotate m))]
    decide
  exact ⟨hi, hd, hp, hl, hm, ha, hlo, hcard⟩

/-- The `21` whole-tone-5 scales in 12-TET partition into `3` disjoint mode orbits of size `7`
(Ionian, Melodic Minor, Neapolitan). -/
theorem wholeTones5_orbit_partition_12 :
    (modeOrbit ionianScale).card = 7 ∧ (modeOrbit melodicMinorScale).card = 7 ∧
    (modeOrbit neapolitanScale).card = 7 ∧
    Disjoint (modeOrbit ionianScale) (modeOrbit melodicMinorScale) ∧
    Disjoint (modeOrbit ionianScale) (modeOrbit neapolitanScale) ∧
    Disjoint (modeOrbit melodicMinorScale) (modeOrbit neapolitanScale) := by
  have hc : ∀ s : Composition 12, (modeOrbit s).card =
      ((Finset.range (max s.length 1)).image (fun m ↦ s.blocks.rotate m)).card := fun s ↦ by
    rw [modeOrbit_def, ← Finset.card_image_of_injective _ (fun _ _ h ↦ Composition.ext h),
      Finset.image_image]
    congr 1; ext m; simp only [Finset.mem_image, Function.comp_apply, iterate_cyclicShift_blocks]
  have hd : ∀ s t : Composition 12,
      Disjoint ((Finset.range (max s.length 1)).image (fun m ↦ s.blocks.rotate m))
        ((Finset.range (max t.length 1)).image (fun m ↦ t.blocks.rotate m)) →
      Disjoint (modeOrbit s) (modeOrbit t) := fun s t hdisj ↦ by
    rw [Finset.disjoint_left]; intro u hus hut
    rw [Finset.disjoint_left] at hdisj
    rw [modeOrbit_def, Finset.mem_image] at hus hut
    obtain ⟨m₁, hm₁, rfl⟩ := hus; obtain ⟨m₂, hm₂, heq⟩ := hut
    exact hdisj (Finset.mem_image_of_mem _ hm₁) (by
      rw [← iterate_cyclicShift_blocks m₁ s, ← heq, iterate_cyclicShift_blocks m₂ t]
      exact Finset.mem_image_of_mem _ hm₂)
  exact ⟨by rw [hc]; decide, by rw [hc]; decide, by rw [hc]; decide,
    hd _ _ (by decide), hd _ _ (by decide), hd _ _ (by decide)⟩

/-- Example 1 (`ex:basic5`): a single active interval track on `X ⊆ 𝒞_n` with positive volume,
panning volumes, and equalizer weights converges as `β → +∞` to the Dirac point mass on
`ω₀ s := decide (R.eval (intervalCount m s.1) j)`. -/
theorem tendsto_singleIntervalTrack_atTop {n K : ℕ} (hn : 1 ≤ n) (isAdd : Bool) (k₀ : Fin K)
    (X : Finset (Composition n)) (m j : ℕ) (R : CompRel) {βVol βPlus βMinus : ℝ}
    (hVol : 0 < βVol) (hPlus : 0 < βPlus) (hMinus : 0 < βMinus) {eqWeights : Fin n → ℝ}
    (hw : ∀ k, 0 < eqWeights k) (ω : X → Bool) :
    let track := genericTrackInteraction X βVol βPlus βMinus eqWeights
      (intervalTrackPlus n m j R X) (intervalTrackMinus n m j R X)
    let mix := mixConsoleInteraction true (fun k ↦ decide (k = k₀)) (fun _ ↦ isAdd)
      (fun _ ↦ track)
    Filter.Tendsto (fun β ↦ boltzmannDist (-interactionHamiltonian mix) β ω) Filter.atTop
      (nhds (if ω = (fun s : X ↦ decide (R.eval (intervalCount m s.1) j)) then 1 else 0)) := by
  intro track mix
  have hmix : mix = track := by
    cases isAdd
    · exact mixConsoleInteraction_single_mult k₀ _
    · exact mixConsoleInteraction_single_add k₀ _
  let w : X → ℝ := fun s ↦ βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
    (if R.eval (intervalCount m s.1) j then βPlus else -βMinus)
  have hE : interactionHamiltonian mix =
      fun ω' : X → Bool ↦ ∑ s : X, iverson (ω' s = true) * w s := by
    ext ω'; rw [hmix, interactionHamiltonian_intervalTrack hn]
  have hne : ∀ s : X, w s ≠ 0 := fun s ↦ by
    dsimp only [w]; split_ifs
    · exact (mul_pos (mul_pos hVol (hw _)) hPlus).ne'
    · exact mul_ne_zero (mul_ne_zero hVol.ne' (hw _).ne') (neg_ne_zero.mpr hMinus.ne')
  have hω₀ : ∀ s : X, (0 < w s → decide (R.eval (intervalCount m s.1) j) = true) ∧
      (w s < 0 → decide (R.eval (intervalCount m s.1) j) = false) := fun s ↦ by
    dsimp only [w]; by_cases hR : R.eval (intervalCount m s.1) j
    · have hpos : 0 < βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
          βPlus := mul_pos (mul_pos hVol (hw _)) hPlus
      simp only [hR, ↓reduceIte]
      exact ⟨fun _ ↦ decide_eq_true trivial, fun hlt ↦ absurd hlt (not_lt_of_gt hpos)⟩
    · have hneg : βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
          (-βMinus) < 0 := mul_neg_of_pos_of_neg (mul_pos hVol (hw _)) (neg_lt_zero.mpr hMinus)
      simp only [hR, ↓reduceIte]
      exact ⟨fun hgt ↦ absurd hgt (not_lt_of_gt hneg), fun _ ↦ decide_eq_false not_false⟩
  rw [hE]
  exact tendsto_boltzmannDist_neg_latticeLinearEnergy_atTop w hne hω₀ ω

/-- Example 2 (`ex:balanceSingle`): a single active balance track on `X ⊆ 𝒞_n` with positive
parameters converges as `β → +∞` to the Dirac point mass on
`ω₀ s := decide (balanceBinPred R j s.1)`
(which for `n = 12, R = .eq, j = 0` selects the `50` balanced scales in `18` mode classes). -/
theorem tendsto_singleBalanceTrack_atTop {n K : ℕ} (hn : 1 ≤ n) (isAdd : Bool) (k₀ : Fin K)
    (X : Finset (Composition n)) (j : ℕ) (R : OrderRel)
    [DecidablePred (balanceBinPred R j (n := n))] {βVol βPlus βMinus : ℝ}
    (hVol : 0 < βVol) (hPlus : 0 < βPlus) (hMinus : 0 < βMinus) {eqWeights : Fin n → ℝ}
    (hw : ∀ k, 0 < eqWeights k) (ω : X → Bool) :
    let track := genericTrackInteraction X βVol βPlus βMinus eqWeights
      (balanceTrackPlus n j R X) (balanceTrackMinus n j R X)
    let mix := mixConsoleInteraction true (fun k ↦ decide (k = k₀)) (fun _ ↦ isAdd)
      (fun _ ↦ track)
    Filter.Tendsto (fun β ↦ boltzmannDist (-interactionHamiltonian mix) β ω) Filter.atTop
      (nhds (if ω = (fun s : X ↦ decide (balanceBinPred R j s.1)) then 1 else 0)) := by
  intro track mix
  have hmix : mix = track := by
    cases isAdd
    · exact mixConsoleInteraction_single_mult k₀ _
    · exact mixConsoleInteraction_single_add k₀ _
  let w : X → ℝ := fun s ↦ βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
    (if balanceBinPred R j s.1 then βPlus else -βMinus)
  have hE : interactionHamiltonian mix =
      fun ω' : X → Bool ↦ ∑ s : X, iverson (ω' s = true) * w s := by
    ext ω'; rw [hmix, interactionHamiltonian_balanceTrack hn]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [w]
    by_cases hB : balanceBinPred R j s.1 <;> simp [hB]
  have hne : ∀ s : X, w s ≠ 0 := fun s ↦ by
    dsimp only [w]; split_ifs
    · exact (mul_pos (mul_pos hVol (hw _)) hPlus).ne'
    · exact mul_ne_zero (mul_ne_zero hVol.ne' (hw _).ne') (neg_ne_zero.mpr hMinus.ne')
  have hω₀ : ∀ s : X, (0 < w s → decide (balanceBinPred R j s.1) = true) ∧
      (w s < 0 → decide (balanceBinPred R j s.1) = false) := fun s ↦ by
    dsimp only [w]; by_cases hB : balanceBinPred R j s.1
    · have hpos : 0 < βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
          βPlus := mul_pos (mul_pos hVol (hw _)) hPlus
      simp only [hB, ↓reduceIte]
      exact ⟨fun _ ↦ decide_eq_true trivial, fun hlt ↦ absurd hlt (not_lt_of_gt hpos)⟩
    · have hneg : βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
          (-βMinus) < 0 := mul_neg_of_pos_of_neg (mul_pos hVol (hw _)) (neg_lt_zero.mpr hMinus)
      simp only [hB, ↓reduceIte]
      exact ⟨fun hgt ↦ absurd hgt (not_lt_of_gt hneg), fun _ ↦ decide_eq_false not_false⟩
  rw [hE]
  exact tendsto_boltzmannDist_neg_latticeLinearEnergy_atTop w hne hω₀ ω

/-! ### Example 3: Complementation via Parameter Negation (`ex:basic5Comp`) -/

/-- General complementation for single-site interval tracks under selective equalizer-weight
negation on a subset of lengths `L`: the equilibrium reverses spin precisely on `s.1.length ∈ L`. -/
theorem tendsto_singleIntervalTrack_selective_neg {n : ℕ} (hn : 1 ≤ n)
    (X : Finset (Composition n)) (m j : ℕ) (R : CompRel) (L : Finset ℕ)
    {βVol βPlus βMinus : ℝ} (hVol : 0 < βVol) (hPlus : 0 < βPlus) (hMinus : 0 < βMinus)
    {eqWeights : Fin n → ℝ} (hw : ∀ k : Fin n, (k.1 + 1 ∈ L → eqWeights k < 0) ∧
      (k.1 + 1 ∉ L → 0 < eqWeights k)) (ω : X → Bool) :
    let track := genericTrackInteraction X βVol βPlus βMinus eqWeights
      (intervalTrackPlus n m j R X) (intervalTrackMinus n m j R X)
    Filter.Tendsto (fun β ↦ boltzmannDist (-interactionHamiltonian track) β ω) Filter.atTop
      (nhds (if ω = (fun s : X ↦ xor (decide (s.1.length ∈ L))
        (decide (R.eval (intervalCount m s.1) j))) then 1 else 0)) := by
  intro track
  let w : X → ℝ := fun s ↦ βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
    (if R.eval (intervalCount m s.1) j then βPlus else -βMinus)
  have hE : interactionHamiltonian track =
      fun ω' : X → Bool ↦ ∑ s : X, iverson (ω' s = true) * w s := by
    ext ω'; rw [interactionHamiltonian_intervalTrack hn]
  have hne : ∀ s : X, w s ≠ 0 := fun s ↦ by
    dsimp only [w]
    have hs := Nat.sub_add_cancel (s.1.length_pos_iff.mpr (by omega))
    have hwe : eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ ≠ 0 := by
      by_cases hL : s.1.length ∈ L
      · exact ((hw _).1 (by simp [hs, hL])).ne
      · exact ((hw _).2 (by simp [hs, hL])).ne'
    split_ifs <;> exact mul_ne_zero (mul_ne_zero hVol.ne' hwe) (by first | exact hPlus.ne' |
      exact neg_ne_zero.mpr hMinus.ne')
  have hω₀ : ∀ s : X,
      (0 < w s → xor (decide (s.1.length ∈ L)) (decide (R.eval (intervalCount m s.1) j)) = true) ∧
      (w s < 0 → xor (decide (s.1.length ∈ L)) (decide (R.eval (intervalCount m s.1) j)) = false) :=
    fun s ↦ by
      dsimp only [w]
      have hs := Nat.sub_add_cancel (s.1.length_pos_iff.mpr (by omega))
      by_cases hL : s.1.length ∈ L <;> by_cases hR : R.eval (intervalCount m s.1) j
      · have hwe := (hw ⟨s.1.length - 1, by have := s.1.length_le; omega⟩).1 (by simp [hs, hL])
        have hneg : βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
            βPlus < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hVol hwe) hPlus
        simp only [hR, ↓reduceIte]
        exact ⟨fun hgt ↦ absurd hgt (not_lt_of_gt hneg), fun _ ↦ by simp [hL]⟩
      · have hwe := (hw ⟨s.1.length - 1, by have := s.1.length_le; omega⟩).1 (by simp [hs, hL])
        have hpos : 0 < βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
            (-βMinus) :=
          mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hVol hwe) (neg_lt_zero.mpr hMinus)
        simp only [hR, ↓reduceIte]
        exact ⟨fun _ ↦ by simp [hL], fun hlt ↦ absurd hlt (not_lt_of_gt hpos)⟩
      · have hwe := (hw ⟨s.1.length - 1, by have := s.1.length_le; omega⟩).2 (by simp [hs, hL])
        have hpos : 0 < βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
            βPlus := mul_pos (mul_pos hVol hwe) hPlus
        simp only [hR, ↓reduceIte]
        exact ⟨fun _ ↦ by simp [hL], fun hlt ↦ absurd hlt (not_lt_of_gt hpos)⟩
      · have hwe := (hw ⟨s.1.length - 1, by have := s.1.length_le; omega⟩).2 (by simp [hs, hL])
        have hneg : βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
            (-βMinus) < 0 := mul_neg_of_pos_of_neg (mul_pos hVol hwe) (neg_lt_zero.mpr hMinus)
        simp only [hR, ↓reduceIte]
        exact ⟨fun hgt ↦ absurd hgt (not_lt_of_gt hneg), fun _ ↦ by simp [hL]⟩
  rw [hE]
  exact tendsto_boltzmannDist_neg_latticeLinearEnergy_atTop w hne hω₀ ω

/-- Complementation by sending `-β → +∞` (`β → -∞`) on an interval track yields the exact
inverted configuration `!decide (R.eval (intervalCount m s.1) j)`. -/
theorem tendsto_singleIntervalTrack_compl_atBot {n : ℕ} (hn : 1 ≤ n)
    (X : Finset (Composition n)) (m j : ℕ) (R : CompRel) {βVol βPlus βMinus : ℝ}
    (hVol : 0 < βVol) (hPlus : 0 < βPlus) (hMinus : 0 < βMinus) {eqWeights : Fin n → ℝ}
    (hw : ∀ k, 0 < eqWeights k) (ω : X → Bool) :
    let track := genericTrackInteraction X βVol βPlus βMinus eqWeights
      (intervalTrackPlus n m j R X) (intervalTrackMinus n m j R X)
    Filter.Tendsto (fun β ↦ boltzmannDist (-interactionHamiltonian track) β ω) Filter.atBot
      (nhds (if ω = (fun s : X ↦ !decide (R.eval (intervalCount m s.1) j)) then 1 else 0)) := by
  intro track
  let w : X → ℝ := fun s ↦ βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
    (if R.eval (intervalCount m s.1) j then βPlus else -βMinus)
  have hE : interactionHamiltonian track =
      fun ω' : X → Bool ↦ ∑ s : X, iverson (ω' s = true) * w s := by
    ext ω'; rw [interactionHamiltonian_intervalTrack hn]
  have hne : ∀ s : X, w s ≠ 0 := fun s ↦ by
    dsimp only [w]; split_ifs
    · exact (mul_pos (mul_pos hVol (hw _)) hPlus).ne'
    · exact mul_ne_zero (mul_ne_zero hVol.ne' (hw _).ne') (neg_ne_zero.mpr hMinus.ne')
  have hω₀ : ∀ s : X, (w s < 0 → (!decide (R.eval (intervalCount m s.1) j)) = true) ∧
      (0 < w s → (!decide (R.eval (intervalCount m s.1) j)) = false) := fun s ↦ by
    dsimp only [w]; by_cases hR : R.eval (intervalCount m s.1) j
    · have hpos : 0 < βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
          βPlus := mul_pos (mul_pos hVol (hw _)) hPlus
      simp only [hR, ↓reduceIte]
      exact ⟨fun hlt ↦ absurd hlt (not_lt_of_gt hpos), fun _ ↦ by simp⟩
    · have hneg : βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
          (-βMinus) < 0 := mul_neg_of_pos_of_neg (mul_pos hVol (hw _)) (neg_lt_zero.mpr hMinus)
      simp only [hR, ↓reduceIte]
      exact ⟨fun _ ↦ by simp, fun hgt ↦ absurd hgt (not_lt_of_gt hneg)⟩
  rw [hE]
  exact tendsto_boltzmannDist_neg_latticeLinearEnergy_atBot w hne hω₀ ω

/-- Complementation on a single balance track as `β → -∞` (`ex:basic5Comp` final remark). -/
theorem tendsto_singleBalanceTrack_compl_atBot {n : ℕ} (hn : 1 ≤ n)
    (X : Finset (Composition n)) (j : ℕ) (R : OrderRel)
    [DecidablePred (balanceBinPred R j (n := n))] {βVol βPlus βMinus : ℝ}
    (hVol : 0 < βVol) (hPlus : 0 < βPlus) (hMinus : 0 < βMinus) {eqWeights : Fin n → ℝ}
    (hw : ∀ k, 0 < eqWeights k) (ω : X → Bool) :
    let track := genericTrackInteraction X βVol βPlus βMinus eqWeights
      (balanceTrackPlus n j R X) (balanceTrackMinus n j R X)
    Filter.Tendsto (fun β ↦ boltzmannDist (-interactionHamiltonian track) β ω) Filter.atBot
      (nhds (if ω = (fun s : X ↦ !decide (balanceBinPred R j s.1)) then 1 else 0)) := by
  intro track
  let w : X → ℝ := fun s ↦ βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
    (if balanceBinPred R j s.1 then βPlus else -βMinus)
  have hE : interactionHamiltonian track =
      fun ω' : X → Bool ↦ ∑ s : X, iverson (ω' s = true) * w s := by
    ext ω'; rw [interactionHamiltonian_balanceTrack hn]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [w]
    by_cases hB : balanceBinPred R j s.1 <;> simp [hB]
  have hne : ∀ s : X, w s ≠ 0 := fun s ↦ by
    dsimp only [w]; split_ifs
    · exact (mul_pos (mul_pos hVol (hw _)) hPlus).ne'
    · exact mul_ne_zero (mul_ne_zero hVol.ne' (hw _).ne') (neg_ne_zero.mpr hMinus.ne')
  have hω₀ : ∀ s : X, (w s < 0 → (!decide (balanceBinPred R j s.1)) = true) ∧
      (0 < w s → (!decide (balanceBinPred R j s.1)) = false) := fun s ↦ by
    dsimp only [w]; by_cases hB : balanceBinPred R j s.1
    · have hpos : 0 < βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
          βPlus := mul_pos (mul_pos hVol (hw _)) hPlus
      simp only [hB, ↓reduceIte]
      exact ⟨fun hlt ↦ absurd hlt (not_lt_of_gt hpos), fun _ ↦ by simp⟩
    · have hneg : βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
          (-βMinus) < 0 := mul_neg_of_pos_of_neg (mul_pos hVol (hw _)) (neg_lt_zero.mpr hMinus)
      simp only [hB, ↓reduceIte]
      exact ⟨fun _ ↦ by simp, fun hgt ↦ absurd hgt (not_lt_of_gt hneg)⟩
  rw [hE]
  exact tendsto_boltzmannDist_neg_latticeLinearEnergy_atBot w hne hω₀ ω

/-- Negating `βVol`, `(βPlus, βMinus)`, or all `eqWeights` negates the Hamiltonian of
`genericTrackInteraction`. -/
theorem interactionHamiltonian_genericTrack_neg_params {n : ℕ} (X : Finset (Composition n))
    (βVol βPlus βMinus : ℝ) (eqWeights : Fin n → ℝ)
    (posComp negComp : Fin n → LocalInteraction X) :
    interactionHamiltonian
        (genericTrackInteraction X (-βVol) βPlus βMinus eqWeights posComp negComp) =
      -interactionHamiltonian
        (genericTrackInteraction X βVol βPlus βMinus eqWeights posComp negComp) ∧
    interactionHamiltonian
        (genericTrackInteraction X βVol (-βPlus) (-βMinus) eqWeights posComp negComp) =
      -interactionHamiltonian
        (genericTrackInteraction X βVol βPlus βMinus eqWeights posComp negComp) ∧
    interactionHamiltonian
        (genericTrackInteraction X βVol βPlus βMinus (-eqWeights) posComp negComp) =
      -interactionHamiltonian
        (genericTrackInteraction X βVol βPlus βMinus eqWeights posComp negComp) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext ω <;>
    simp only [interactionHamiltonian_genericTrackInteraction, Pi.neg_apply]
  · ring
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring

/-- In Example 3 (`ex:basic5Comp`), complementing the `< 5` whole-tone interval track in 12-TET
recovers the `22` scales with `5 ≤ intervalCount 2 s`. -/
theorem not_compRel_lt_five_iff_five_le (s : Composition 12) :
    (!decide (CompRel.lt.eval (intervalCount 2 s) 5)) = true ↔
      intervalCount 2 s = 5 ∨ s = hexatonicScale := by
  change (!decide (intervalCount 2 s < 5)) = true ↔ _
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, five_le_intervalCount_two_iff]

/-! ### Examples 4 & 5: `Subspace` and `Freeze` with `βMinus = 0` (`ex:Subspace`, `ex:Freeze`) -/

/-- Examples 4 & 5 (`ex:Subspace`, `ex:Freeze`): setting `βMinus = 0` on an interval track makes
non-`P` sites have exact `Bernoulli(1/2)` marginals for every `β : ℝ`, and concentrates uniformly
onto configurations with `P`-sites `On` (as `β → +∞`) or `Off` (as `β → -∞`). -/
theorem singleIntervalTrack_zero_betaMinus_subspace_freeze {n : ℕ} (hn : 1 ≤ n)
    (X : Finset (Composition n)) (m j : ℕ) (R : CompRel) {βVol βPlus : ℝ}
    (hVol : 0 < βVol) (hPlus : 0 < βPlus) {eqWeights : Fin n → ℝ} (hw : ∀ k, 0 < eqWeights k) :
    let track := genericTrackInteraction X βVol βPlus 0 eqWeights
      (intervalTrackPlus n m j R X) (intervalTrackMinus n m j R X)
    let P : Composition n → Prop := fun s ↦ R.eval (intervalCount m s) j
    let countNP : ℕ := (Finset.univ.filter fun s : X ↦ ¬ P s.1).card
    (∀ (β : ℝ) (s : X) (b : Bool), ¬ P s.1 →
      singleSiteBernoulli (-track) β s b = 1 / 2) ∧
    (∀ ω : X → Bool, Filter.Tendsto (fun β ↦ boltzmannDist (-interactionHamiltonian track) β ω)
      Filter.atTop (nhds (if ∀ s : X, P s.1 → ω s = true
        then ((2 ^ countNP : ℕ) : ℝ)⁻¹ else 0))) ∧
    (∀ ω : X → Bool, Filter.Tendsto (fun β ↦ boltzmannDist (-interactionHamiltonian track) β ω)
      Filter.atBot (nhds (if ∀ s : X, P s.1 → ω s = false
        then ((2 ^ countNP : ℕ) : ℝ)⁻¹ else 0))) := by
  intro track P countNP
  let w : X → ℝ := fun s ↦ βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
    (if P s.1 then βPlus else 0)
  have hE : interactionHamiltonian track =
      fun ω' : X → Bool ↦ ∑ s : X, iverson (ω' s = true) * w s := by
    ext ω'
    rw [interactionHamiltonian_intervalTrack hn]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [w, P]; by_cases hP : R.eval (intervalCount m s.1) j <;> simp [hP]
  have hnot_lt : ∀ s : X, ¬ w s < 0 := fun s ↦ by
    dsimp only [w]; split_ifs
    · exact not_lt_of_gt (mul_pos (mul_pos hVol (hw _)) hPlus)
    · simp
  have hpos_iff : ∀ s : X, 0 < w s ↔ P s.1 := fun s ↦ by
    dsimp only [w]; split_ifs with hP
    · exact iff_of_true (mul_pos (mul_pos hVol (hw _)) hPlus) hP
    · exact iff_of_false (by simp) hP
  have hzero_iff : ∀ s : X, w s = 0 ↔ ¬ P s.1 := fun s ↦ by
    dsimp only [w]; split_ifs with hP
    · exact iff_of_false (mul_pos (mul_pos hVol (hw _)) hPlus).ne' (not_not.mpr hP)
    · simp [hP]
  let w2 : X → ℝ := fun s ↦ w s / 2
  have hzero2 : ∀ s : X, w2 s = 0 ↔ ¬ P s.1 := fun s ↦
    (div_eq_zero_iff.trans (or_iff_left two_ne_zero)).trans (hzero_iff s)
  have hpos2 : ∀ s : X, 0 < w2 s ↔ P s.1 := fun s ↦
    (div_pos_iff_of_pos_right zero_lt_two).trans (hpos_iff s)
  have hnot_lt2 : ∀ s : X, ¬ w2 s < 0 := fun s hlt ↦ by
    dsimp only [w2] at hlt
    exact hnot_lt s (by linarith)
  refine ⟨fun β s b hs ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_⟩
  · refine singleSiteBernoulli_eq_half (-track) β s ?_ b
    have hconst : ∀ b' : Bool, track {s} (fun _ ↦ b') = 0 := fun b' ↦ by
      rw [genericTrackInteraction_apply]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
      dsimp only [P] at hs
      simp [hs]
    simp [hconst]
  · have ht := tendsto_boltzmannDist_neg_spinLinearEnergy_degenerate_atTop w2 ω
    rw [hE]
    simp_rw [boltzmannDist_neg_latticeLinearEnergy_eq w]
    have hc_eq : (Finset.univ.filter fun s : X ↦ w2 s = 0).card = countNP :=
      congrArg Finset.card (Finset.filter_congr fun s _ ↦ hzero2 s)
    have hp_eq : (∀ s : X, (0 < w2 s → ω s = true) ∧ (w2 s < 0 → ω s = false)) ↔
        (∀ s : X, P s.1 → ω s = true) :=
      ⟨fun h s hp ↦ (h s).1 ((hpos2 s).mpr hp),
        fun h s ↦ ⟨fun hw ↦ h s ((hpos2 s).mp hw), fun hlt ↦ absurd hlt (hnot_lt2 s)⟩⟩
    dsimp only at ht
    rw [hc_eq] at ht
    simp only [hp_eq] at ht
    exact ht
  · have hneg_E : ∀ β, boltzmannDist (-interactionHamiltonian track) β ω =
        boltzmannDist (-spinLinearEnergy (-w2)) (-β) ω := fun β ↦ by
      rw [hE, boltzmannDist_neg_latticeLinearEnergy_eq w]
      have hsw : ∀ ω', spinLinearEnergy (-w2) ω' = -spinLinearEnergy w2 ω' := fun ω' ↦ by
        simp [spinLinearEnergy_def, Finset.sum_neg_distrib, mul_neg]
      have harg : ∀ ω', -(-β) * (-spinLinearEnergy (-w2) ω') =
          -β * (-spinLinearEnergy w2 ω') := fun ω' ↦ by
        rw [hsw]; ring
      rw [boltzmannDist_apply, boltzmannDist_apply, partitionFunction_def, partitionFunction_def]
      exact congrArg₂ (· / ·) (congrArg Real.exp (harg ω).symm)
        (Finset.sum_congr rfl fun ω' _ ↦ congrArg Real.exp (harg ω').symm)
    have ht := (tendsto_boltzmannDist_neg_spinLinearEnergy_degenerate_atTop (-w2) ω).comp
      Filter.tendsto_neg_atBot_atTop
    have hc_eq : (Finset.univ.filter fun s : X ↦ (-w2) s = 0).card = countNP :=
      congrArg Finset.card (Finset.filter_congr fun s _ ↦ neg_eq_zero.trans (hzero2 s))
    have hp_eq : (∀ s : X, (0 < (-w2) s → ω s = true) ∧ ((-w2) s < 0 → ω s = false)) ↔
        (∀ s : X, P s.1 → ω s = false) :=
      ⟨fun h s hp ↦ (h s).2 (neg_lt_zero.mpr ((hpos2 s).mpr hp)),
        fun h s ↦ ⟨fun hlt ↦ absurd (neg_pos.mp hlt) (hnot_lt2 s),
          fun hlt ↦ h s ((hpos2 s).mp (neg_lt_zero.mp hlt))⟩⟩
    simp only [hc_eq, hp_eq] at ht
    exact ht.congr fun β ↦ (hneg_E β).symm

/-- Stabilization of the `Subspace` and `Freeze` chains in Examples 4 & 5 (`ex:Subspace`,
`ex:Freeze`) onto `X₀.filter P` and `X₀.filter (¬ P ·)`, respectively. -/
theorem subspace_and_freeze_chain_interval {n : ℕ} (X₀ : Finset (Composition n))
    (P : Composition n → Prop) [DecidablePred P] :
    (∀ (X : ℕ → Finset (Composition n)) (ω : ∀ j, X j → Bool),
      (∀ j, X (j + 1) = subspaceStep (X j) (ω j)) → X 0 = X₀ →
      (∀ j (s : X j), P s.1 → ω j s = true) →
      (∀ s ∈ X₀, ¬ P s → ∃ j, ∃ h : s ∈ X j, ω j ⟨s, h⟩ = false) →
      ∃ M₀ : ℕ, (∀ k, X (M₀ + k) = X M₀) ∧ X M₀ = X₀.filter P) ∧
    (∀ (F : ℕ → Finset (Composition n)) (ω : ℕ → X₀ → Bool),
      F 0 = ∅ → (∀ j, F (j + 1) = freezeStep X₀ (F j) (ω j)) →
      (∀ j (s : X₀), P s.1 → ω j s = false) →
      (∀ s : X₀, ¬ P s.1 → ∃ j, ω j s = true) →
      ∃ M₀ : ℕ, (∀ k, F (M₀ + k) = F M₀) ∧ F M₀ = X₀.filter (fun s ↦ ¬ P s)) := by
  refine ⟨fun X ω hchain h0 hP hNP ↦ ?_, fun F ω h0 hchain hP hNP ↦ ?_⟩
  · have hant : ∀ j, X (j + 1) ⊆ X j := fun j ↦ hchain j ▸ subspaceStep_subset (X j) (ω j)
    have hle : ∀ a b, a ≤ b → X b ⊆ X a := fun a b hab ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
      induction d with | zero => exact Finset.Subset.refl _ | succ d ih => exact (hant _).trans ih
    obtain ⟨M₀, hstab⟩ := exists_stabilize_antitone_finset X hant
    refine ⟨M₀, hstab, Finset.Subset.antisymm ?_ ?_⟩
    · intro s hs; rw [Finset.mem_filter]
      have hs0 : s ∈ X₀ := h0 ▸ hle 0 M₀ (Nat.zero_le M₀) hs
      refine ⟨hs0, ?_⟩
      by_contra hnp
      obtain ⟨j, _, hfalse⟩ := hNP s hs0 hnp
      have hsj : s ∈ X (j + 1) :=
        hle (j + 1) (M₀ + (j + 1)) (Nat.le_add_left _ _) (hstab (j + 1) ▸ hs)
      rw [hchain j, mem_subspaceStep_iff] at hsj
      obtain ⟨_, htrue⟩ := hsj; rw [hfalse] at htrue; exact Bool.false_ne_true htrue
    · intro s hs; rw [Finset.mem_filter] at hs
      have hind : ∀ j, s ∈ X j := fun j ↦ by
        induction j with
        | zero => exact h0.symm ▸ hs.1
        | succ j ih => rw [hchain j, mem_subspaceStep_iff]; exact ⟨ih, hP j ⟨s, ih⟩ hs.2⟩
      exact hind M₀
  · have hsub : ∀ j, F j ⊆ X₀ := fun j ↦ by
      induction j with
      | zero => rw [h0]; exact Finset.empty_subset _
      | succ j ih => rw [hchain j]; exact freezeStep_subset ih (ω j)
    obtain ⟨M₀, hstab⟩ := exists_stabilize_monotone_finset_subset F
      fun j ↦ ⟨hchain j ▸ subset_freezeStep X₀ (F j) (ω j), hsub j⟩
    refine ⟨M₀, hstab, Finset.Subset.antisymm ?_ ?_⟩
    · intro s hs; rw [Finset.mem_filter]; refine ⟨hsub M₀ hs, ?_⟩
      intro hp
      have hind : ∀ j, s ∉ F j := fun j ↦ by
        induction j with
        | zero => rw [h0]; exact Finset.notMem_empty s
        | succ j ih =>
          rw [hchain j, mem_freezeStep_iff]; rintro (hf | ⟨hx, htrue⟩)
          · exact ih hf
          · have hf := hP j ⟨s, hx⟩ hp; rw [hf] at htrue; exact Bool.false_ne_true htrue
      exact hind M₀ hs
    · intro s hs; rw [Finset.mem_filter] at hs
      obtain ⟨j, hj⟩ := hNP ⟨s, hs.1⟩ hs.2
      have hmono : ∀ a b, a ≤ b → F a ⊆ F b := fun a b hab ↦ by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
        induction d with
        | zero => exact Finset.Subset.refl _
        | succ d ih => exact ih.trans (hchain _ ▸ subset_freezeStep X₀ _ _)
      have hsj : s ∈ F (j + 1) := by rw [hchain j, mem_freezeStep_iff]; exact .inr ⟨hs.1, hj⟩
      exact hstab (j + 1) ▸ hmono (j + 1) (M₀ + (j + 1)) (Nat.le_add_left _ _) hsj

/-! ### Example 6: Single Modes Track and Length-6 Orbits (`ex:modesSingle`) -/

/-- Messiaen mode V (`(1, 1, 4, 1, 1, 4)`) in 12-TET (`FigModesLess6`). -/
def messiaenVScale : Composition 12 := ⟨[1, 1, 4, 1, 1, 4], by decide, by decide⟩
/-- Messiaen II truncated scale (`(1, 2, 3, 1, 2, 3)`) in 12-TET (`FigModesLess6`). -/
def messiaenIITruncScale : Composition 12 := ⟨[1, 2, 3, 1, 2, 3], by decide, by decide⟩
/-- Raga Indupriya India scale (`(1, 3, 2, 1, 3, 2)`) in 12-TET (`FigModesLess6`). -/
def ragaIndupriyaScale : Composition 12 := ⟨[1, 3, 2, 1, 3, 2], by decide, by decide⟩
/-- Raga Vasanta Pentachord 5aug scale (`(1, 3, 1, 3, 1, 3)`) in 12-TET (`FigModesLess6`). -/
def ragaVasantaScale : Composition 12 := ⟨[1, 3, 1, 3, 1, 3], by decide, by decide⟩

/-- Explicit classification of the `12` length-6 scales in 12-TET having `< 6` modes:
`1` scale (`hexatonicScale`) with `1` mode, `2` scales (`modeOrbit ragaVasantaScale`) with `2`
modes, and `9` scales (three disjoint size-3 orbits: Messiaen V, Messiaen II Truncated, and Raga
Indupriya) with `3` modes. -/
theorem length_6_submaximal_orbits_12 :
    (modeOrbit ragaVasantaScale).card = 2 ∧
    (modeOrbit messiaenVScale).card = 3 ∧
    (modeOrbit messiaenIITruncScale).card = 3 ∧
    (modeOrbit ragaIndupriyaScale).card = 3 ∧
    ((compositionsOfLength 12 6).filter fun s ↦ (modeOrbit s).card = 1) = {hexatonicScale} ∧
    ((compositionsOfLength 12 6).filter fun s ↦ (modeOrbit s).card = 2) =
      modeOrbit ragaVasantaScale ∧
    ((compositionsOfLength 12 6).filter fun s ↦ (modeOrbit s).card = 3) =
      modeOrbit messiaenVScale ∪ modeOrbit messiaenIITruncScale ∪ modeOrbit ragaIndupriyaScale := by
  have hc : ∀ s : Composition 12, (modeOrbit s).card =
      ((Finset.range (max s.length 1)).image (fun m ↦ s.blocks.rotate m)).card := fun s ↦ by
    rw [modeOrbit_def, ← Finset.card_image_of_injective _ (fun _ _ h ↦ Composition.ext h),
      Finset.image_image]
    congr 1; ext m; simp only [Finset.mem_image, Function.comp_apply, iterate_cyclicShift_blocks]
  have hrv : (modeOrbit ragaVasantaScale).card = 2 := by rw [hc]; decide
  have hmv : (modeOrbit messiaenVScale).card = 3 := by rw [hc]; decide
  have hmi : (modeOrbit messiaenIITruncScale).card = 3 := by rw [hc]; decide
  have hri : (modeOrbit ragaIndupriyaScale).card = 3 := by rw [hc]; decide
  have hhex1 : (modeOrbit hexatonicScale).card = 1 :=
    (card_modeOrbit_eq_one_iff (by omega) hexatonicScale).mpr
      (Composition.ext (by rw [cyclicShift_blocks]; decide))
  have hsub1 : {hexatonicScale} ⊆ (compositionsOfLength 12 6).filter
      fun s ↦ (modeOrbit s).card = 1 := by
    intro s hs; rw [Finset.mem_singleton.mp hs, Finset.mem_filter, mem_compositionsOfLength]
    exact ⟨by decide, hhex1⟩
  have heq1 : (compositionsOfLength 12 6).filter (fun s ↦ (modeOrbit s).card = 1) =
      {hexatonicScale} := (Finset.eq_of_subset_of_card_le hsub1 (by
    rw [Finset.card_singleton, card_length_6_orbit_decomposition_12.1])).symm
  have horb_len : ∀ s : Composition 12, s.length = 6 →
      ∀ t ∈ modeOrbit s, t ∈ compositionsOfLength 12 6 ∧ (modeOrbit t).card = (modeOrbit s).card :=
    fun s hs t ht ↦ ⟨mem_compositionsOfLength.mpr ((length_eq_of_mem_modeOrbit ht).trans hs),
      by rw [modeOrbit_eq_of_mem ht]⟩
  have hsub2 : modeOrbit ragaVasantaScale ⊆ (compositionsOfLength 12 6).filter
      fun s ↦ (modeOrbit s).card = 2 := fun t ht ↦ by
    have h := horb_len ragaVasantaScale rfl t ht
    exact Finset.mem_filter.mpr ⟨h.1, h.2.trans hrv⟩
  have heq2 : (compositionsOfLength 12 6).filter (fun s ↦ (modeOrbit s).card = 2) =
      modeOrbit ragaVasantaScale := (Finset.eq_of_subset_of_card_le hsub2 (by
    rw [hrv, card_length_6_orbit_decomposition_12.2.1])).symm
  have hd : ∀ s t : Composition 12,
      Disjoint ((Finset.range (max s.length 1)).image (fun m ↦ s.blocks.rotate m))
        ((Finset.range (max t.length 1)).image (fun m ↦ t.blocks.rotate m)) →
      Disjoint (modeOrbit s) (modeOrbit t) := fun s t hdisj ↦ by
    rw [Finset.disjoint_left]; intro u hus hut; rw [Finset.disjoint_left] at hdisj
    rw [modeOrbit_def, Finset.mem_image] at hus hut
    obtain ⟨m₁, hm₁, rfl⟩ := hus; obtain ⟨m₂, hm₂, heq⟩ := hut
    exact hdisj (Finset.mem_image_of_mem _ hm₁) (by
      rw [← iterate_cyclicShift_blocks m₁ s, ← heq, iterate_cyclicShift_blocks m₂ t]
      exact Finset.mem_image_of_mem _ hm₂)
  have hd12 : Disjoint (modeOrbit messiaenVScale) (modeOrbit messiaenIITruncScale) :=
    hd _ _ (by decide)
  have hd13 : Disjoint (modeOrbit messiaenVScale) (modeOrbit ragaIndupriyaScale) :=
    hd _ _ (by decide)
  have hd23 : Disjoint (modeOrbit messiaenIITruncScale) (modeOrbit ragaIndupriyaScale) :=
    hd _ _ (by decide)
  have hsub3 : modeOrbit messiaenVScale ∪ modeOrbit messiaenIITruncScale ∪
      modeOrbit ragaIndupriyaScale ⊆ (compositionsOfLength 12 6).filter
        fun s ↦ (modeOrbit s).card = 3 := fun t ht ↦ by
    simp only [Finset.mem_union] at ht
    rcases ht with (h1 | h2) | h3
    · have h := horb_len messiaenVScale rfl t h1; exact Finset.mem_filter.mpr ⟨h.1, h.2.trans hmv⟩
    · have h := horb_len messiaenIITruncScale rfl t h2
      exact Finset.mem_filter.mpr ⟨h.1, h.2.trans hmi⟩
    · have h := horb_len ragaIndupriyaScale rfl t h3
      exact Finset.mem_filter.mpr ⟨h.1, h.2.trans hri⟩
  have hcard3 : (modeOrbit messiaenVScale ∪ modeOrbit messiaenIITruncScale ∪
      modeOrbit ragaIndupriyaScale).card = 9 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12, hmv, hmi, hri]
  have heq3 : (compositionsOfLength 12 6).filter (fun s ↦ (modeOrbit s).card = 3) =
      modeOrbit messiaenVScale ∪ modeOrbit messiaenIITruncScale ∪ modeOrbit ragaIndupriyaScale :=
    (Finset.eq_of_subset_of_card_le hsub3 (by
      rw [hcard3, card_length_6_orbit_decomposition_12.2.2.1])).symm
  exact ⟨hrv, hmv, hmi, hri, heq1, heq2, heq3⟩

/-- Example 6, `=` case (`ex:modesSingle`): a single active modes track concentrates as `β → +∞`
onto `ω₀ s := decide ((orbitIn X s.1).card = j)`. -/
theorem tendsto_singleModesTrack_eq_atTop {n K : ℕ} (hn : 1 ≤ n) (isAdd : Bool) (k₀ : Fin K)
    (mag : Bool) (X F : Finset (Composition n)) (j : ℕ) {βVol βPlus βMinus : ℝ}
    (hVol : 0 < βVol) (hPlus : 0 < βPlus) (hMinus : 0 < βMinus) {eqWeights : Fin n → ℝ}
    (hw : ∀ k, 0 < eqWeights k) (ω : X → Bool) :
    let track := genericTrackInteraction X βVol βPlus βMinus eqWeights
      (modesTrackPlus n j .eq mag X F) (modesTrackMinus n j .eq mag X F)
    let mix := mixConsoleInteraction true (fun k ↦ decide (k = k₀)) (fun _ ↦ isAdd)
      (fun _ ↦ track)
    Filter.Tendsto (fun β ↦ boltzmannDist (-interactionHamiltonian mix) β ω) Filter.atTop
      (nhds (if ω = (fun s : X ↦ decide ((orbitIn X s.1).card = j)) then 1 else 0)) := by
  intro track mix
  have hmix : mix = track := by
    cases isAdd
    · exact mixConsoleInteraction_single_mult k₀ _
    · exact mixConsoleInteraction_single_add k₀ _
  let w : X → ℝ := fun s ↦ βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
    (if (orbitIn X s.1).card = j then βPlus else -βMinus)
  have hE : interactionHamiltonian mix = spinLinearEnergy w := by
    ext ω'; rw [hmix, interactionHamiltonian_modesTrack_eq hn]; rfl
  have hne : ∀ s : X, w s ≠ 0 := fun s ↦ by
    dsimp only [w]; split_ifs
    · exact (mul_pos (mul_pos hVol (hw _)) hPlus).ne'
    · exact mul_ne_zero (mul_ne_zero hVol.ne' (hw _).ne') (neg_ne_zero.mpr hMinus.ne')
  have hω₀ : ∀ s : X, (0 < w s → decide ((orbitIn X s.1).card = j) = true) ∧
      (w s < 0 → decide ((orbitIn X s.1).card = j) = false) := fun s ↦ by
    dsimp only [w]; by_cases hC : (orbitIn X s.1).card = j
    · have hpos : 0 < βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
          βPlus := mul_pos (mul_pos hVol (hw _)) hPlus
      simp only [hC, ↓reduceIte]
      exact ⟨fun _ ↦ decide_eq_true trivial, fun hlt ↦ absurd hlt (not_lt_of_gt hpos)⟩
    · have hneg : βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
          (-βMinus) < 0 := mul_neg_of_pos_of_neg (mul_pos hVol (hw _)) (neg_lt_zero.mpr hMinus)
      simp only [hC, ↓reduceIte]
      exact ⟨fun hgt ↦ absurd hgt (not_lt_of_gt hneg), fun _ ↦ decide_eq_false not_false⟩
  rw [hE]
  exact tendsto_boltzmannDist_neg_spinLinearEnergy_atTop w hne hω₀ ω

/-- Example 6, `≤` case (`ex:modesSingle`, `j = 1`, `mag = false`): the Hamiltonian of the modes
track is nonpositive everywhere and attains its maximum `0` iff every mode orbit in `X` has at most
one `On` scale; consequently, as `β → +∞` (`0 < βVol, βMinus, eqWeights`), `boltzmannDist`
concentrates uniformly onto configurations with `≤ 1` `On` scale per mode orbit, and any maximal
configuration yields an `IsModeTransversal X T` (of cardinality `351` when `X = univ`, `n = 12`). -/
theorem modesTrack_le_one_transversal_equilibrium {n : ℕ} (hn : 1 ≤ n)
    (X F : Finset (Composition n)) {βVol βPlus βMinus : ℝ} (hVol : 0 < βVol)
    (hMinus : 0 < βMinus) {eqWeights : Fin n → ℝ} (hw : ∀ k, 0 < eqWeights k) :
    let track := genericTrackInteraction X βVol βPlus βMinus eqWeights
      (modesTrackPlus n 1 .le false X F) (modesTrackMinus n 1 .le false X F)
    let M : Set (X → Bool) := {ω : X → Bool | ∀ A ∈ orbitRegions X, onCount A ω ≤ 1}
    (∀ ω : X → Bool, interactionHamiltonian track ω ≤ 0) ∧
    (∀ ω : X → Bool, interactionHamiltonian track ω = 0 ↔ ω ∈ M) ∧
    (∀ ω : X → Bool, Filter.Tendsto (fun β ↦ boltzmannDist (-interactionHamiltonian track) β ω)
      Filter.atTop (nhds (if ω ∈ M then (Set.ncard M : ℝ)⁻¹ else 0))) ∧
    (∀ ω : X → Bool, (∀ A ∈ orbitRegions X, onCount A ω = 1) →
      let T : Finset (Composition n) := Finset.univ.filter fun s ↦ ∃ h : s ∈ X, ω ⟨s, h⟩ = true
      IsModeTransversal X T ∧ T.card = transversalDim X) := by
  intro track M
  have heq_neg : ∀ ω : X → Bool, -interactionHamiltonian track ω =
      βVol * βMinus * ∑ A ∈ orbitRegions X,
        eqWeights ⟨orbitLength X A - 1, by have := orbitLength_le X A; omega⟩ *
          iverson (1 < onCount A ω) := fun ω ↦ by
    rw [interactionHamiltonian_modesTrack_le_one hn]; simp [neg_neg]
  have hnonneg : ∀ ω : X → Bool, 0 ≤ -interactionHamiltonian track ω := fun ω ↦ by
    rw [heq_neg]; exact mul_nonneg (mul_pos hVol hMinus).le
      (Finset.sum_nonneg fun A _ ↦ mul_nonneg (hw _).le (iverson_nonneg _))
  have hzero_iff : ∀ ω : X → Bool, interactionHamiltonian track ω = 0 ↔ ω ∈ M := fun ω ↦ by
    rw [← neg_eq_zero, heq_neg, mul_eq_zero, or_iff_right (mul_pos hVol hMinus).ne',
      Finset.sum_eq_zero_iff_of_nonneg (fun A _ ↦ mul_nonneg (hw _).le (iverson_nonneg _))]
    refine ⟨fun h A hA ↦ by
      have hi := mul_eq_zero.mp (h A hA) |>.resolve_left (hw _).ne'
      rw [iverson_eq_zero_iff, not_lt] at hi; exact hi, fun h A hA ↦ ?_⟩
    rw [iverson_false _ (not_lt.mpr (h A hA)), mul_zero]
  have hoff_in : (fun _ : X ↦ false) ∈ M := fun A _ ↦ by
    rw [onCount_def, Finset.sum_eq_zero fun _ _ ↦ iverson_false _ Bool.false_ne_true]
    exact zero_le_one
  have hinf : (Finset.univ : Finset (X → Bool)).inf' Finset.univ_nonempty
      (-interactionHamiltonian track) = 0 := le_antisymm
    ((Finset.inf'_le (-interactionHamiltonian track) (Finset.mem_univ (fun _ ↦ false))).trans_eq
      (neg_eq_zero.mpr ((hzero_iff _).mpr hoff_in)))
    (Finset.le_inf' _ _ fun ω _ ↦ hnonneg ω)
  have ht : ∀ ω : X → Bool, Filter.Tendsto
      (fun β ↦ boltzmannDist (-interactionHamiltonian track) β ω) Filter.atTop
      (nhds (if ω ∈ M then (Set.ncard M : ℝ)⁻¹ else 0)) := fun ω ↦ by
    have ht0 := tendsto_boltzmannDist_atTop_of_set (-interactionHamiltonian track) ω
    have hset : {ω' : X → Bool | -interactionHamiltonian track ω' = 0} = M := by
      ext ω'; simp only [Set.mem_ofPred_eq, neg_eq_zero]; exact hzero_iff ω'
    have hcond : ((-interactionHamiltonian track) ω =
        (Finset.univ : Finset (X → Bool)).inf' Finset.univ_nonempty (-interactionHamiltonian track))
        ↔ ω ∈ M := by
      rw [hinf, Pi.neg_apply, neg_eq_zero, hzero_iff]
    have heq0 : ((-interactionHamiltonian track) ω = 0) ↔ ω ∈ M := by
      rw [Pi.neg_apply, neg_eq_zero, hzero_iff]
    have hset' : {ω' : X → Bool | (-interactionHamiltonian track) ω' = 0} = M := by
      ext ω'; simp only [Set.mem_ofPred_eq, Pi.neg_apply, neg_eq_zero]; exact hzero_iff ω'
    rw [hinf] at ht0
    dsimp only at ht0
    rw [hset'] at ht0
    simp only [heq0] at ht0
    exact ht0
  refine ⟨fun ω ↦ neg_nonneg.mp (hnonneg ω), hzero_iff, ht, fun ω h1 ↦ ?_⟩
  intro T
  have hT_mem : ∀ s : Composition n, s ∈ T ↔ ∃ h : s ∈ X, ω ⟨s, h⟩ = true := fun s ↦ by
    simp [T]
  have hT_tr : IsModeTransversal X T := by
    rw [isModeTransversal_iff]; refine ⟨fun t ht ↦ ?_, fun s hs ↦ ?_⟩
    · obtain ⟨h, _⟩ := (hT_mem t).mp ht; exact ⟨t, h, self_mem_modeOrbit t⟩
    · let A := orbitIn X s
      have hA : A ∈ orbitRegions X :=
        mem_orbitRegions_iff.mpr (isOrbitRegion_iff.mpr ⟨⟨s, hs⟩, rfl⟩)
      have hon : ((A.filter fun y ↦ ω y = true).card : ℝ) = 1 := by
        rw [← onCount_eq_card_filter]; exact h1 A hA
      have hcard : (A.filter fun y ↦ ω y = true).card = 1 := by exact_mod_cast hon
      obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp hcard
      obtain ⟨hy₀A, hy₀_t⟩ := Finset.mem_filter.mp (hy₀ ▸ Finset.mem_singleton_self y₀)
      refine ⟨y₀.1, ⟨(hT_mem y₀.1).mpr ⟨y₀.2, hy₀_t⟩, mem_orbitIn_iff.mp hy₀A⟩, ?_⟩
      rintro t ⟨htT, hts⟩
      obtain ⟨htX, ht_on⟩ := (hT_mem t).mp htT
      have hmem : (⟨t, htX⟩ : X) ∈ A.filter (fun y ↦ ω y = true) :=
        Finset.mem_filter.mpr ⟨mem_orbitIn_iff.mpr hts, ht_on⟩
      rw [hy₀, Finset.mem_singleton] at hmem
      exact congrArg Subtype.val hmem
  exact ⟨hT_tr, hT_tr.card_eq_transversalDim⟩

end Papers.arxiv_2507_00071
