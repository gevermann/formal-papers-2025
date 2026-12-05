module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shital H. Joshi and Ekta Shah,
"Topological (F,G)-shadowing property", arXiv:2507.03982 (v1),
https://arxiv.org/abs/2507.03982. Original paper copyright (c) 2025 Shital H. Joshi and
Ekta Shah, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode and
Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2507_03982/README.md.
-/

public import Papers.arxiv_2507_03982.Families
public import Papers.arxiv_2507_03982.Preliminaries

import Papers.arxiv_2507_03982.ChainComponents

/-!
# Thick Shadowing and Four-Way Shadowing Equivalence on Chain-Recurrent Systems

This module formalizes the thick-shadowing lifting theorem and the four-way equivalence of
topological shadowing properties on compact chain-recurrent dynamical systems from Section 3 of
Shital H. Joshi and Ekta Shah, *Topological $(\mathscr{F}, \mathscr{G})$-shadowing property*
(`arXiv:2507.03982v1`):

1. **Thick tracing of pseudo-orbits inside $\mathrm{CR}(f)$** (Lemma 3.10):
   if every global $D$-pseudo-orbit contained in $\mathrm{CR}(f)$ can be $E$-traced, then every
   $D$-pseudo-orbit inside $\mathrm{CR}(f)$ on a thick set $T \subseteq \mathbb{N}$ can be
   $E$-traced on some thick subset $T' \subseteq T$
   (`exists_thick_subset_uniformShadowsOn_of_chainRecurrent`).
2. **Topological shadowing implies $(\mathscr{F}_t, \mathscr{F}_t)$-shadowing** (Theorem 3.11):
   on any compact uniform space (and hence on any compact pseudometric space), classical
   topological shadowing implies topological $(\mathscr{F}_t, \mathscr{F}_t)$-shadowing
   (`HasUniformShadowing.hasUniformFGShadowing_thickFamily`,
   `HasMetricShadowing.hasMetricFGShadowing_thickFamily`).
3. **Four-way equivalence for chain-recurrent compact systems** (Theorem 3.3):
   when $\mathrm{CR}(f) = X$ on a compact uniform space, topological shadowing, topological
   $(\mathscr{D}, \mathscr{F}_t)$-shadowing, topological $(\mathscr{F}_t, \mathscr{F}_t)$-shadowing,
   and topological $(\{\mathbb{N}\}, \mathscr{F}_t)$-shadowing are pairwise equivalent
   (`hasUniformShadowing_tfae_of_chainRecurrentSet_eq_univ`,
   `hasMetricShadowing_tfae_of_chainRecurrentSet_eq_univ`, and pairwise equivalences).
4. **Infinite compact Hausdorff witnesses**:
   on the compact Cantor space `ℕ → Bool`, the continuous surjective shift satisfies
   $\mathrm{CR}(\sigma) = X$ and all four equivalent shadowing properties simultaneously, whereas on
   the compact connected unit interval $[0, 1]$, the identity map satisfies
   $\mathrm{CR}(\mathrm{id}) = [0, 1]$ while failing all four properties.

## Main declarations

- `exists_thick_subset_uniformShadowsOn_of_chainRecurrent`:
  thick-subset tracing of $D$-pseudo-orbits in $\mathrm{CR}(f)$.
- `HasUniformShadowing.hasUniformFGShadowing_thickFamily`,
  `HasMetricShadowing.hasMetricFGShadowing_thickFamily`:
  topological and metric shadowing imply $(\mathscr{F}_t, \mathscr{F}_t)$-shadowing on compact
  spaces.
- `HasUniformFGShadowing.hasUniformShadowing_of_chainRecurrentSet_eq_univ`,
  `hasUniformShadowing_tfae_of_chainRecurrentSet_eq_univ`,
  `hasUniformShadowing_iff_hasUniformFGShadowing_densityOne_thick`,
  `hasUniformShadowing_iff_hasUniformFGShadowing_thick_thick`,
  `hasUniformShadowing_iff_hasUniformFGShadowing_singletonUniv_thick`,
  `hasMetricShadowing_tfae_of_chainRecurrentSet_eq_univ`,
  `hasMetricShadowing_iff_hasMetricFGShadowing_densityOne_thick`,
  `hasMetricShadowing_iff_hasMetricFGShadowing_thick_thick`,
  `hasMetricShadowing_iff_hasMetricFGShadowing_singletonUniv_thick`:
  four-way uniform and metric equivalences when $\mathrm{CR}(f) = X$.
- `hasUniformShadowing_cantorShift`, `isChainMixingUniform_cantorShift`,
  `isChainMixingUniform_id_unitInterval`, `not_hasUniformFiniteShadowing_id_unitInterval`,
  `not_hasUniformShadowing_id_unitInterval`, `surjective_cantorShift`,
  `chainRecurrentSet_cantorShift_eq_univ`,
  `hasUniformFGShadowing_densityOne_thick_cantorShift`,
  `hasUniformFGShadowing_thick_thick_cantorShift`,
  `hasUniformFGShadowing_singletonUniv_thick_cantorShift`,
  `chainRecurrentSet_id_unitInterval_eq_univ`,
  `not_hasUniformFGShadowing_singletonUniv_thick_id_unitInterval`,
  `not_hasUniformFGShadowing_densityOne_thick_id_unitInterval`,
  `not_hasUniformFGShadowing_thick_thick_id_unitInterval`:
  infinite compact Hausdorff positive and negative witnesses on `ℕ → Bool` and $[0, 1]$.

## Source correspondence

Corresponds to `Draft_7.tex` (`arXiv:2507.03982v1`):
- Section 3, Theorem 3.3 (`\label{T2}`, L210–218 and L314–321):
  `HasUniformFGShadowing.hasUniformShadowing_of_chainRecurrentSet_eq_univ`,
  `hasUniformShadowing_tfae_of_chainRecurrentSet_eq_univ`,
  `hasUniformShadowing_iff_hasUniformFGShadowing_densityOne_thick`,
  `hasUniformShadowing_iff_hasUniformFGShadowing_thick_thick`,
  `hasUniformShadowing_iff_hasUniformFGShadowing_singletonUniv_thick`,
  `hasMetricShadowing_tfae_of_chainRecurrentSet_eq_univ`,
  `hasMetricShadowing_iff_hasMetricFGShadowing_densityOne_thick`,
  `hasMetricShadowing_iff_hasMetricFGShadowing_thick_thick`,
  `hasMetricShadowing_iff_hasMetricFGShadowing_singletonUniv_thick`.
- Section 3, Lemma 3.10 (`\label{L6}`, L290–292):
  `exists_thick_subset_uniformShadowsOn_of_chainRecurrent`.
- Section 3, Theorem 3.11 (`\label{T1}`, L298–305):
  `HasUniformShadowing.hasUniformFGShadowing_thickFamily`,
  `HasMetricShadowing.hasMetricFGShadowing_thickFamily`.

## Formalization notes

- **Arbitrary entourages in Lemma 3.10 (`\label{L6}`, L290–292)**: Because internal
  chain-reachability need not be symmetric for asymmetric entourages `D ∈ 𝓤 X`
  (`not_symmetric_chainRecurrentRel_bool_id` in `ChainComponents.lean`), the finite
  component decomposition and period greatest common divisor in the proof of Lemma 3.10 are carried
  out on the mutual chain-reachability components `MutualChainRecurrentRel f D`, so
  Lemma 3.10 holds unconditionally without openness or symmetry assumptions on `D`.
- **Open symmetric sub-entourage in the proof of Theorem 3.3 (`\label{T2}`, L318–321)**: In L318,
  reversing a finite `D`-chain via `∼_D` on `CR(f) = X` requires `ChainRecurrentRel f D` to be
  symmetric; shrinking the `(ℕ, ℱ_t)`-shadowing entourage `D₁ ∈ 𝓤 X` to an open symmetric
  entourage `D ∈ 𝓤 X` with `D ⊆ D₁` before invoking finite shadowing yields the
  stated unconditional theorem on arbitrary compact uniform spaces.
-/

namespace Papers.arxiv_2507_03982

public section

open Filter Function Set TopologicalSpace Dynamics
open scoped Topology Uniformity SetRel

/-! ### 1. Combinatorial and Chain-Splicing Helpers for Thick Pseudo-Orbits -/

section ThickHelpers

private lemma exists_const_Icc_of_convex {α : Type*} {r : ℕ → α} (m d : ℕ) :
    ∀ {S : Finset α} {a b : ℕ}, S.card = m + 1 → a + (m + 1) * (d + 1) ≤ b + 1 →
      (∀ j ∈ Set.Icc a b, r j ∈ S) →
      (∀ i₁ i₂ i₃ : ℕ, a ≤ i₁ → i₁ ≤ i₂ → i₂ ≤ i₃ → i₃ ≤ b → r i₁ = r i₃ → r i₁ = r i₂) →
      ∃ α₀ β₀ : ℕ, a ≤ α₀ ∧ α₀ + d ≤ β₀ ∧ β₀ ≤ b ∧ ∀ j ∈ Set.Icc α₀ β₀, r j = r α₀ := by
  classical
  induction m with
  | zero =>
    intro S a b hcard hlen hmem _
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
    refine ⟨a, a + d, le_rfl, le_rfl, by omega, fun j hj ↦ ?_⟩
    have hja : j ∈ Set.Icc a b := ⟨hj.1, by have := hj.2; omega⟩
    have haa : a ∈ Set.Icc a b := ⟨le_rfl, by omega⟩
    have hjc : r j = c := Finset.mem_singleton.mp (hc ▸ hmem j hja)
    have hac : r a = c := Finset.mem_singleton.mp (hc ▸ hmem a haa)
    exact hjc.trans hac.symm
  | succ m ih =>
    intro S a b hcard hlen hmem hconv
    have hmul : (m + 1 + 1) * (d + 1) = (d + 1) + (m + 1) * (d + 1) := by ring
    have hpos : 1 ≤ (m + 1) * (d + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos d)
    by_cases hall : ∀ j ∈ Set.Icc a (a + d), r j = r a
    · exact ⟨a, a + d, le_rfl, le_rfl, by omega, hall⟩
    · push Not at hall
      obtain ⟨j₀, ⟨haj₀, hj₀d⟩, hj₀_ne⟩ := hall
      let a' : ℕ := a + d + 1
      let S' : Finset α := S.erase (r a)
      have hra : r a ∈ S := hmem a ⟨le_rfl, by omega⟩
      have hcard' : S'.card = m + 1 := by
        rw [Finset.card_erase_of_mem hra, hcard]
        rfl
      have hlen' : a' + (m + 1) * (d + 1) ≤ b + 1 := by dsimp [a']; omega
      have hmem' : ∀ j ∈ Set.Icc a' b, r j ∈ S' := fun j hj ↦ by
        have hj1 : a + d + 1 ≤ j := hj.1
        refine Finset.mem_erase.mpr ⟨fun hjeq ↦ hj₀_ne ?_, hmem j ⟨by omega, hj.2⟩⟩
        exact (hconv a j₀ j le_rfl haj₀ (by omega) hj.2 hjeq.symm).symm
      have hconv' : ∀ i₁ i₂ i₃ : ℕ, a' ≤ i₁ → i₁ ≤ i₂ → i₂ ≤ i₃ → i₃ ≤ b →
          r i₁ = r i₃ → r i₁ = r i₂ :=
        fun i₁ i₂ i₃ h1 h2 h3 h4 heq ↦ hconv i₁ i₂ i₃ (by dsimp [a'] at h1; omega) h2 h3 h4 heq
      obtain ⟨α₀, β₀, hα₀, hβ₀_len, hβ₀_hi, hconst⟩ := ih hcard' hlen' hmem' hconv'
      exact ⟨α₀, β₀, by dsimp [a'] at hα₀; omega, hβ₀_len, hβ₀_hi, hconst⟩

private lemma chainAppend_mem_CR {X : Type*} [UniformSpace X] {f : X → X} {p q : ℕ}
    {c₁ c₂ : ℕ → X} (hjoin : c₁ p = c₂ 0) (hc₁ : ∀ i ≤ p, c₁ i ∈ chainRecurrentSet f)
    (hc₂ : ∀ i ≤ q, c₂ i ∈ chainRecurrentSet f) :
    ∀ i ≤ p + q, chainAppend p c₁ c₂ i ∈ chainRecurrentSet f := fun i hi ↦ by
  by_cases hip : i ≤ p
  · rw [chainAppend_of_le hjoin hip]
    exact hc₁ i hip
  · rw [show i = p + (i - p) by omega, chainAppend_add]
    exact hc₂ (i - p) (by omega)

private lemma splice_chains_at_strictMono {X : Type*} [UniformSpace X] {f : X → X}
    {D : Set (X × X)} {A : ℕ → ℕ} (hA : StrictMono A) {d₀ : ℕ → X} {seg : ℕ → ℕ → X}
    (hd₀_CR : ∀ i ≤ A 0, d₀ i ∈ chainRecurrentSet f)
    (hd₀_ch : IsUniformChain f D (A 0) d₀)
    (hd₀_join : d₀ (A 0) = seg 0 0)
    (hseg_CR : ∀ s : ℕ, ∀ k ≤ A (s + 1) - A s, seg s k ∈ chainRecurrentSet f)
    (hseg_ch : ∀ s : ℕ, IsUniformChain f D (A (s + 1) - A s) (seg s))
    (hseg_join : ∀ s : ℕ, seg s (A (s + 1) - A s) = seg (s + 1) 0) :
    ∃ w : ℕ → X, (∀ i : ℕ, w i ∈ chainRecurrentSet f) ∧ IsUniformPseudoOrbit f D w ∧
      ∀ s : ℕ, ∀ i ∈ Set.Icc (A s) (A (s + 1)), w i = seg s (i - A s) := by
  classical
  have hcov : ∀ i : ℕ, A 0 ≤ i → ∃ s : ℕ, i ∈ Set.Ico (A s) (A (s + 1)) := fun i hi ↦ by
    have hex : ∃ s : ℕ, i < A s := ⟨i + 1, lt_of_lt_of_le (Nat.lt_succ_self i) (hA.id_le _)⟩
    let s₁ : ℕ := Nat.find hex
    have hs₁_lt : i < A s₁ := Nat.find_spec hex
    have hs₁_pos : 0 < s₁ := by
      by_contra hs0
      rw [show s₁ = 0 by omega] at hs₁_lt
      omega
    have hnot : ¬ (i < A (s₁ - 1)) := Nat.find_min hex (by omega)
    exact ⟨s₁ - 1, by omega, by simpa [show s₁ - 1 + 1 = s₁ by omega] using hs₁_lt⟩
  have huniq : ∀ {s₁ s₂ i : ℕ}, i ∈ Set.Ico (A s₁) (A (s₁ + 1)) →
      i ∈ Set.Ico (A s₂) (A (s₂ + 1)) → s₁ = s₂ := by
    rintro s₁ s₂ i ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : A (s₁ + 1) ≤ A s₂ := hA.monotone hlt; omega
    · have : A (s₂ + 1) ≤ A s₁ := hA.monotone hgt; omega
  let w : ℕ → X := fun i ↦
    if hi : A 0 ≤ i then
      seg (Classical.choose (hcov i hi)) (i - A (Classical.choose (hcov i hi)))
    else d₀ i
  have hw_ico : ∀ (s i : ℕ), i ∈ Set.Ico (A s) (A (s + 1)) → w i = seg s (i - A s) := by
    intro s i hi
    have hi0 : A 0 ≤ i := (hA.monotone (Nat.zero_le s)).trans hi.1
    have hseq : Classical.choose (hcov i hi0) = s := huniq (Classical.choose_spec (hcov i hi0)) hi
    simp only [w, hi0, ↓reduceDIte, hseq]
  have hw_icc : ∀ (s i : ℕ), i ∈ Set.Icc (A s) (A (s + 1)) → w i = seg s (i - A s) := by
    intro s i ⟨hi1, hi2⟩
    rcases lt_or_eq_of_le hi2 with hlt | rfl
    · exact hw_ico s i ⟨hi1, hlt⟩
    · rw [hw_ico (s + 1) (A (s + 1)) ⟨le_rfl, hA (Nat.lt_succ_self _)⟩, Nat.sub_self, hseg_join s]
  refine ⟨w, fun i ↦ ?_, isUniformPseudoOrbit_iff.mpr fun i ↦ ?_, hw_icc⟩
  · by_cases hi0 : A 0 ≤ i
    · obtain ⟨s, hs1, hs2⟩ := hcov i hi0
      rw [hw_ico s i ⟨hs1, hs2⟩]
      exact hseg_CR s (i - A s) (by omega)
    · simp only [w, hi0, ↓reduceDIte]
      exact hd₀_CR i (by omega)
  · by_cases hi0 : A 0 ≤ i
    · obtain ⟨s, hs1, hs2⟩ := hcov i hi0
      rw [hw_icc s i ⟨hs1, Nat.le_of_lt hs2⟩, hw_icc s (i + 1) ⟨by omega, hs2⟩,
        show i + 1 - A s = i - A s + 1 by omega]
      exact isUniformChain_iff.mp (hseg_ch s) (i - A s) (by omega)
    · have hwi : w i = d₀ i := by simp only [w, hi0, ↓reduceDIte]
      have hwi1 : w (i + 1) = d₀ (i + 1) := by
        by_cases heq : i + 1 = A 0
        · rw [heq, hw_icc 0 (A 0) ⟨le_rfl, (hA (Nat.zero_lt_one)).le⟩, Nat.sub_self, hd₀_join]
        · have hnot1 : ¬ (A 0 ≤ i + 1) := by omega
          simp only [w, hnot1, ↓reduceDIte]
      rw [hwi, hwi1]
      exact isUniformChain_iff.mp hd₀_ch i (by omega)

private lemma exists_prefix_chain_in_CR {X : Type*} [UniformSpace X] {f : X → X}
    {D : Set (X × X)} {z y : X} {L₀ ℓ A₀ : ℕ} (hL₀ : L₀ ∈ closedChainLengthsInCR f D z)
    (hℓ_le : ℓ ≤ A₀) {cin : ℕ → X} (hcin0 : cin 0 = z) (hcinℓ : cin ℓ = y)
    (hcinCR : ∀ k ≤ ℓ, cin k ∈ chainRecurrentSet f) (hcin_ch : IsUniformChain f D ℓ cin) :
    ∃ d₀ : ℕ → X, d₀ A₀ = y ∧ (∀ i ≤ A₀, d₀ i ∈ chainRecurrentSet f) ∧
      IsUniformChain f D A₀ d₀ := by
  obtain ⟨hL₀_pos, cloop, hcloop0, hcloopL, hcloopCR, hcloop_ch⟩ :=
    mem_closedChainLengthsInCR_iff.mp hL₀
  let p₀ : ℕ := A₀ - ℓ
  let shift : ℕ := L₀ - p₀ % L₀
  let wpre : ℕ → X := fun j ↦ cloop ((j + shift) % L₀)
  have hwpre_po : IsUniformPseudoOrbit f D wpre := by
    have hper := hcloop_ch.periodicPseudoOrbit hL₀_pos (hcloopL.trans hcloop0.symm)
    refine isUniformPseudoOrbit_iff.mpr fun j ↦ ?_
    simpa only [wpre, show j + 1 + shift = j + shift + 1 by omega] using
      isUniformPseudoOrbit_iff.mp hper (j + shift)
  have hwpre_join : wpre p₀ = cin 0 := by
    dsimp only [wpre, shift]
    have := Nat.mod_lt p₀ hL₀_pos; have := Nat.div_add_mod p₀ L₀
    rw [show p₀ + (L₀ - p₀ % L₀) = L₀ * (p₀ / L₀ + 1) by rw [Nat.mul_add, Nat.mul_one]; omega,
      Nat.mul_mod_right, hcloop0, hcin0]
  have hp₀_len : p₀ + ℓ = A₀ := by dsimp [p₀]; omega
  refine ⟨chainAppend p₀ wpre cin, ?_, ?_, ?_⟩
  · rw [← hp₀_len, chainAppend_add, hcinℓ]
  · rw [← hp₀_len]
    exact chainAppend_mem_CR hwpre_join
      (fun _ _ ↦ hcloopCR _ (Nat.le_of_lt (Nat.mod_lt _ hL₀_pos))) hcinCR
  · rw [← hp₀_len]
    exact (isUniformChain_iff.mpr fun j _ ↦ isUniformPseudoOrbit_iff.mp hwpre_po j).append
      hcin_ch hwpre_join

private lemma exists_exact_bridge_chain_in_CR {X : Type*} [UniformSpace X] {f : X → X}
    {D : Set (X × X)} {z x₁ y₂ : X} {kA M₁ B a₁ b₁ a₂ ℓ₁ r₁ ℓ₂ : ℕ} (hkA_pos : 0 < kA)
    (hM₁_mem : ∀ t ≥ M₁, t * kA ∈ closedChainLengthsInCR f D z)
    (hab₁ : a₁ ≤ b₁) (hℓ₁ : ℓ₁ ≤ B) (hr₁_pos : 0 < r₁) (hr₁ : r₁ ≤ B) (hℓ₂ : ℓ₂ ≤ B)
    (hpad : b₁ + (2 * B + M₁ * kA + 1) ≤ a₂)
    (hloop_dvd : kA ∣ ℓ₁ + (b₁ - a₁) + r₁)
    (hmod_eq : (a₁ + B * kA - ℓ₁) % kA = (a₂ + B * kA - ℓ₂) % kA)
    {cout cin : ℕ → X} (hcout0 : cout 0 = x₁) (hcoutr : cout r₁ = z)
    (hcoutCR : ∀ k ≤ r₁, cout k ∈ chainRecurrentSet f) (hcout_ch : IsUniformChain f D r₁ cout)
    (hcin0 : cin 0 = z) (hcinℓ : cin ℓ₂ = y₂)
    (hcinCR : ∀ k ≤ ℓ₂, cin k ∈ chainRecurrentSet f) (hcin_ch : IsUniformChain f D ℓ₂ cin) :
    ∃ d : ℕ → X, d 0 = x₁ ∧ d (a₂ - b₁) = y₂ ∧
      (∀ k ≤ a₂ - b₁, d k ∈ chainRecurrentSet f) ∧ IsUniformChain f D (a₂ - b₁) d := by
  have hBkA : B ≤ B * kA := Nat.le_mul_of_pos_right B hkA_pos
  let u₁ : ℕ := a₁ + B * kA - ℓ₁
  let u₂ : ℕ := a₂ + B * kA - ℓ₂
  let L_loop : ℕ := ℓ₁ + (b₁ - a₁) + r₁
  let G : ℕ := (a₂ - b₁) - (r₁ + ℓ₂)
  have hM₁kA_le : M₁ * kA ≤ G := by change M₁ * kA ≤ (a₂ - b₁) - (r₁ + ℓ₂); omega
  have hu_eq : u₂ = u₁ + L_loop + G := by
    change a₂ + B * kA - ℓ₂ =
      (a₁ + B * kA - ℓ₁) + (ℓ₁ + (b₁ - a₁) + r₁) + ((a₂ - b₁) - (r₁ + ℓ₂))
    omega
  have hdvd_diff : kA ∣ L_loop + G := by
    have hmod_u : u₁ % kA = u₂ % kA := hmod_eq
    have := Nat.div_add_mod u₁ kA; have := Nat.div_add_mod u₂ kA
    have hq_le : u₁ / kA ≤ u₂ / kA :=
      Nat.le_of_mul_le_mul_left (show kA * (u₁ / kA) ≤ kA * (u₂ / kA) by omega) hkA_pos
    exact ⟨u₂ / kA - u₁ / kA, by rw [Nat.mul_sub]; omega⟩
  have hdvd_G : kA ∣ G := (Nat.dvd_add_right hloop_dvd).mp hdvd_diff
  let t : ℕ := G / kA
  have htG : t * kA = G := Nat.div_mul_cancel hdvd_G
  have ht_ge : M₁ ≤ t := Nat.le_of_mul_le_mul_right (htG.symm ▸ hM₁kA_le) hkA_pos
  obtain ⟨hG_pos, cmid, hcmid0, hcmidG, hcmidCR, hcmid_ch⟩ :=
    mem_closedChainLengthsInCR_iff.mp (htG ▸ hM₁_mem t ht_ge)
  have hj_mid : cmid G = cin 0 := hcmidG.trans hcin0.symm
  have hj_out : cout r₁ = chainAppend G cmid cin 0 := by
    rw [chainAppend_of_lt hG_pos, hcoutr, hcmid0]
  have hlen_eq : r₁ + (G + ℓ₂) = a₂ - b₁ := by
    change r₁ + (((a₂ - b₁) - (r₁ + ℓ₂)) + ℓ₂) = a₂ - b₁; omega
  refine ⟨chainAppend r₁ cout (chainAppend G cmid cin), ?_, ?_, ?_,
    hlen_eq ▸ hcout_ch.append (hcmid_ch.append hcin_ch hj_mid) hj_out⟩
  · rw [chainAppend_of_lt hr₁_pos, hcout0]
  · rw [← hlen_eq, chainAppend_add, chainAppend_add, hcinℓ]
  · rw [← hlen_eq]
    exact chainAppend_mem_CR hj_out hcoutCR (chainAppend_mem_CR hj_mid hcmidCR hcinCR)

private lemma exists_infinite_class_blocks {X : Type*} [UniformSpace X] [CompactSpace X]
    {f : X → X} (hf : Continuous f) {D : Set (X × X)} (hD : D ∈ 𝓤 X)
    {T : Set ℕ} (hT : T.IsThick) {x : ℕ → X}
    (hxCR : ∀ i : ℕ, x i ∈ chainRecurrentSet f) (hxPO : IsUniformPseudoOrbitOn f D T x) :
    ∃ (z₀ : chainRecurrentSet f) (a b : ℕ → ℕ),
      (∀ m : ℕ, a m + (m + 1) ≤ b m) ∧
      (∀ m : ℕ, b m < a (m + 1)) ∧
      (∀ m : ℕ, Set.Icc (a m) (b m) ⊆ T) ∧
      (∀ m : ℕ, ∀ j ∈ Set.Icc (a m) (b m),
        MutualChainRecurrentRel f D z₀ ⟨x j, hxCR j⟩) := by
  classical
  let xSub : ℕ → chainRecurrentSet f := fun i ↦ ⟨x i, hxCR i⟩
  let cls : chainRecurrentSet f → Set (chainRecurrentSet f) :=
    fun u ↦ {y : chainRecurrentSet f | MutualChainRecurrentRel f D u y}
  have hcls_eq : ∀ {u v : chainRecurrentSet f},
      cls u = cls v ↔ MutualChainRecurrentRel f D u v := by
    intro u v
    refine ⟨fun heq ↦ ?_, fun huv ↦ Set.ext fun y ↦ ⟨fun huy ↦ huv.symm.trans huy,
      fun hvy ↦ huv.trans hvy⟩⟩
    have hvv : v ∈ cls v := MutualChainRecurrentRel.refl hf hD v
    rw [← heq] at hvv
    exact hvv
  have hchain_seg : ∀ {a₀ b₀ i₁ i₂ : ℕ}, Set.Icc a₀ b₀ ⊆ T →
      a₀ ≤ i₁ → i₁ < i₂ → i₂ ≤ b₀ → ChainRecurrentRel f D (xSub i₁) (xSub i₂) := by
    intro a₀ b₀ i₁ i₂ hsub h1 hlt h2
    refine chainRecurrentRel_iff.mpr (isUniformChainInFromTo_iff.mpr
      ⟨i₂ - i₁, fun k ↦ x (i₁ + k), by omega, by simp [xSub],
        by simp [xSub, show i₁ + (i₂ - i₁) = i₂ by omega], fun k _ ↦ hxCR _,
        isUniformChain_iff.mpr fun k hk ↦ ?_⟩)
    simpa only [Nat.add_assoc] using
      isUniformPseudoOrbitOn_iff.mp hxPO (i₁ + k) (hsub ⟨by omega, by omega⟩)
  have hconv_T : ∀ {a₀ b₀ : ℕ}, Set.Icc a₀ b₀ ⊆ T →
      ∀ i₁ i₂ i₃ : ℕ, a₀ ≤ i₁ → i₁ ≤ i₂ → i₂ ≤ i₃ → i₃ ≤ b₀ →
        cls (xSub i₁) = cls (xSub i₃) → cls (xSub i₁) = cls (xSub i₂) := by
    intro a₀ b₀ hsub i₁ i₂ i₃ h01 h12 h23 h3b heq13
    rcases eq_or_lt_of_le h12 with rfl | hlt12
    · rfl
    · rcases eq_or_lt_of_le h23 with rfl | hlt23
      · exact heq13
      · have hrel13 := hcls_eq.mp heq13
        have hrel12 := hchain_seg hsub h01 hlt12 (h23.trans h3b)
        have hrel23 := hchain_seg hsub (h01.trans h12) hlt23 h3b
        exact hcls_eq.mpr ⟨hrel12, hrel23.trans hrel13.2⟩
  have hfin := finite_mutualChainRecurrentClasses hf hD
  let S : Finset (Set (chainRecurrentSet f)) := hfin.toFinset
  have hmem_S : ∀ i : ℕ, cls (xSub i) ∈ S := fun i ↦ hfin.mem_toFinset.mpr ⟨xSub i, rfl⟩
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨cls (xSub 0), hmem_S 0⟩
  have hstep : ∀ (k N : ℕ), ∃ α₀ β₀ : ℕ,
      N ≤ α₀ ∧ α₀ + (k + 1) ≤ β₀ ∧ Set.Icc α₀ β₀ ⊆ T ∧
      ∀ j ∈ Set.Icc α₀ β₀, cls (xSub j) = cls (xSub α₀) := by
    intro k N
    let len : ℕ := S.card * (k + 2)
    have hlen_pos : 1 ≤ len := Nat.mul_pos hS_pos (by omega)
    obtain ⟨p₀, hp₀⟩ := Set.isThick_iff.mp hT (N + len)
    let a₀ : ℕ := p₀ + N
    let b₀ : ℕ := a₀ + len - 1
    have hsub_T : Set.Icc a₀ b₀ ⊆ T := fun j ⟨hj1, hj2⟩ ↦ by
      rw [show j = p₀ + (j - p₀) by dsimp [a₀] at hj1; omega]
      exact hp₀ (j - p₀) (by dsimp [a₀, b₀] at hj1 hj2; omega)
    have hlen_card : a₀ + (S.card - 1 + 1) * (k + 1 + 1) ≤ b₀ + 1 := by
      rw [show S.card - 1 + 1 = S.card by omega, show k + 1 + 1 = k + 2 by omega]
      change a₀ + len ≤ a₀ + len - 1 + 1
      omega
    obtain ⟨α₀, β₀, hα₀, hβ₀_len, hβ₀_hi, hconst⟩ :=
      exists_const_Icc_of_convex (r := fun i ↦ cls (xSub i)) (S.card - 1) (k + 1)
        (S := S) (a := a₀) (b := b₀) (by omega) hlen_card
        (fun j _ ↦ hmem_S j) (hconv_T hsub_T)
    exact ⟨α₀, β₀, by dsimp [a₀] at hα₀; omega, hβ₀_len,
      fun j hj ↦ hsub_T ⟨hα₀.trans hj.1, hj.2.trans hβ₀_hi⟩, hconst⟩
  choose sα sβ hs_lo hs_len hs_sub hs_const using hstep
  let blk : ℕ → ℕ × ℕ := fun k ↦
    Nat.rec (sα 0 0, sβ 0 0) (fun k' prev ↦ (sα (k' + 1) (prev.2 + 1), sβ (k' + 1) (prev.2 + 1))) k
  let α : ℕ → ℕ := fun k ↦ (blk k).1
  let β : ℕ → ℕ := fun k ↦ (blk k).2
  have hαβ_len : ∀ k : ℕ, α k + (k + 1) ≤ β k := fun k ↦ by cases k <;> exact hs_len _ _
  have hαβ_sub : ∀ k : ℕ, Set.Icc (α k) (β k) ⊆ T := fun k ↦ by cases k <;> exact hs_sub _ _
  have hαβ_const : ∀ k : ℕ, ∀ j ∈ Set.Icc (α k) (β k), cls (xSub j) = cls (xSub (α k)) :=
    fun k ↦ by cases k <;> exact hs_const _ _
  have hαβ_gap : ∀ k : ℕ, β k < α (k + 1) := fun k ↦ hs_lo (k + 1) (β k + 1)
  have hlt_cross : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → β k₁ < α k₂ := by
    intro k₁ k₂ hlt
    induction k₂, hlt using Nat.le_induction with
    | base => exact hαβ_gap k₁
    | succ k' _ ih => have := hαβ_len k'; have := hαβ_gap k'; omega
  let tag : ℕ → S := fun k ↦ ⟨cls (xSub (α k)), hmem_S (α k)⟩
  obtain ⟨C₀, hC₀_inf⟩ := Finite.exists_infinite_fiber tag
  obtain ⟨z₀, hz₀_eq⟩ := hfin.mem_toFinset.mp C₀.2
  let F : Set ℕ := {k : ℕ | cls (xSub (α k)) = cls z₀}
  have hF_inf : F.Infinite := by
    refine (Set.infinite_coe_iff.mp hC₀_inf).mono fun k hk ↦ ?_
    have hval : (tag k).1 = C₀.1 := congrArg Subtype.val hk
    exact hval.trans hz₀_eq.symm
  let idx : ℕ → ℕ := fun m ↦
    Nat.rec hF_inf.nonempty.choose (fun _ prev ↦ (hF_inf.exists_gt prev).choose) m
  have hidx_mem : ∀ m : ℕ, idx m ∈ F := fun m ↦ by
    cases m with
    | zero => exact hF_inf.nonempty.choose_spec
    | succ m' => exact (hF_inf.exists_gt (idx m')).choose_spec.1
  have hidx_lt : ∀ m : ℕ, idx m < idx (m + 1) :=
    fun m ↦ (hF_inf.exists_gt (idx m)).choose_spec.2
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ hidx_lt
  refine ⟨z₀, fun m ↦ α (idx m), fun m ↦ β (idx m),
    fun m ↦ by
      dsimp only
      have h1 := hαβ_len (idx m)
      have h2 : m ≤ idx m := hidx_mono.id_le m
      omega,
    fun m ↦ hlt_cross (hidx_lt m),
    fun m ↦ hαβ_sub (idx m),
    fun m j hj ↦ hcls_eq.mp ((hidx_mem m).symm.trans (hαβ_const (idx m) j hj).symm)⟩

end ThickHelpers

/-! ### 2. Thick Tracing of Pseudo-Orbits in `chainRecurrentSet f` -/

section ThickShadowingMain

variable {X : Type*} [UniformSpace X] [CompactSpace X]

private lemma exists_global_pseudoOrbit_matching_thick_blocks {f : X → X} (hf : Continuous f)
    {D : Set (X × X)} (hD : D ∈ 𝓤 X) {T : Set ℕ} (hT : T.IsThick) {x : ℕ → X}
    (hxCR : ∀ i : ℕ, x i ∈ chainRecurrentSet f) (hxPO : IsUniformPseudoOrbitOn f D T x) :
    ∃ (A B_end : ℕ → ℕ) (w : ℕ → X),
      (∀ s : ℕ, A s + (s + 1) ≤ B_end s) ∧
      (∀ s : ℕ, Set.Icc (A s) (B_end s) ⊆ T) ∧
      (∀ i : ℕ, w i ∈ chainRecurrentSet f) ∧
      IsUniformPseudoOrbit f D w ∧
      (∀ s : ℕ, ∀ j ∈ Set.Icc (A s) (B_end s), w j = x j) := by
  classical
  obtain ⟨z₀, a, b, hab_len, hab_gap, hab_sub, hab_cls⟩ :=
    exists_infinite_class_blocks hf hD hT hxCR hxPO
  have ha_mono : StrictMono a :=
    strictMono_nat_of_lt_succ fun m ↦ by have := hab_len m; have := hab_gap m; omega
  obtain ⟨B, _, hB⟩ := exists_uniform_bound_mutualChainRecurrentClass hf hD z₀
  obtain ⟨kA, hkA_pos, hkA_gcd⟩ :=
    exists_pos_gcd_closedChainLengthsInCR_on_mutualClass hf hD z₀
  have hkA_z₀ := hkA_gcd z₀ (MutualChainRecurrentRel.refl hf hD z₀)
  have hkA_dvd : ∀ n ∈ closedChainLengthsInCR f D z₀.1, kA ∣ n := (hkA_z₀ kA).mp dvd_rfl
  obtain ⟨M₀, hM₀⟩ := exists_forall_mul_mem_of_addClosed
    (fun _ ha _ hb ↦ add_mem_closedChainLengthsInCR ha hb) hkA_pos hkA_z₀
  let M₁ : ℕ := max M₀ 1
  have hM₁_mem : ∀ t ≥ M₁, t * kA ∈ closedChainLengthsInCR f D z₀.1 :=
    fun t ht ↦ hM₀ t ((le_max_left M₀ 1).trans ht)
  choose ℓ cin hℓ1 hℓB hcin0 hcinℓ hcinCR hcin_ch using fun m : ℕ ↦
    (hB ⟨x (a m), hxCR (a m)⟩ (hab_cls m (a m) ⟨le_rfl, by have := hab_len m; omega⟩)).2
  choose r cout hr1 hrB hcout0 hcoutr hcoutCR hcout_ch using fun m : ℕ ↦
    (hB ⟨x (b m), hxCR (b m)⟩ (hab_cls m (b m) ⟨by have := hab_len m; omega, le_rfl⟩)).1
  let u : ℕ → ℕ := fun m ↦ a m + B * kA - ℓ m
  let φ : ℕ → Fin kA := fun m ↦ ⟨u m % kA, Nat.mod_lt (u m) hkA_pos⟩
  obtain ⟨φ₀, hφ₀_inf⟩ := Finite.exists_infinite_fiber φ
  have hP_inf : (φ ⁻¹' {φ₀}).Infinite := Set.infinite_coe_iff.mp hφ₀_inf
  have hex_P : ∀ K : ℕ, ∃ m ∈ φ ⁻¹' {φ₀}, K ≤ a m ∧ K ≤ m := fun K ↦ by
    obtain ⟨m, hmP, hmK⟩ := hP_inf.exists_gt K
    exact ⟨m, hmP, hmK.le.trans (have hle : m ≤ a m := ha_mono.id_le m; hle), hmK.le⟩
  choose nextM hnext_P hnext_a hnext_ge using hex_P
  let pad : ℕ := 2 * B + M₁ * kA + 1
  let mseq : ℕ → ℕ := fun s ↦ Nat.rec (nextM B) (fun _ prev ↦ nextM (b prev + pad)) s
  have hm_P : ∀ s : ℕ, φ (mseq s) = φ₀ := fun s ↦ by cases s <;> exact hnext_P _
  have hm_lt : ∀ s : ℕ, mseq s < mseq (s + 1) := fun s ↦ by
    have h1 : b (mseq s) + pad ≤ mseq (s + 1) := hnext_ge (b (mseq s) + pad)
    have h2 := hab_len (mseq s)
    have h3 : mseq s ≤ a (mseq s) := ha_mono.id_le (mseq s)
    dsimp [pad] at h1; omega
  have hm_mono : StrictMono mseq := strictMono_nat_of_lt_succ hm_lt
  have ha0_ge : B ≤ a (mseq 0) := hnext_a B
  have hbridge_pad : ∀ s : ℕ, b (mseq s) + pad ≤ a (mseq (s + 1)) :=
    fun s ↦ hnext_a (b (mseq s) + pad)
  let A : ℕ → ℕ := fun s ↦ a (mseq s)
  let B_end : ℕ → ℕ := fun s ↦ b (mseq s)
  have hA_mono : StrictMono A := ha_mono.comp hm_mono
  have hblk_ch : ∀ m : ℕ, IsUniformChain f D (b m - a m) (fun j ↦ x (a m + j)) := fun m ↦
    isUniformChain_iff.mpr fun j hj ↦ by
      simpa only [Nat.add_assoc] using
        isUniformPseudoOrbitOn_iff.mp hxPO (a m + j) (hab_sub m ⟨by omega, by omega⟩)
  have hloop_dvd : ∀ m : ℕ, kA ∣ ℓ m + (b m - a m) + r m := fun m ↦ by
    apply hkA_dvd
    have hj1 : cin m (ℓ m) = x (a m + 0) := by simp [hcinℓ m]
    have hj2 : chainAppend (ℓ m) (cin m) (fun j ↦ x (a m + j)) (ℓ m + (b m - a m)) =
        cout m 0 := by
      rw [chainAppend_add, show a m + (b m - a m) = b m by have := hab_len m; omega, hcout0 m]
    refine mem_closedChainLengthsInCR_iff.mpr ⟨by have := hℓ1 m; omega,
      chainAppend (ℓ m + (b m - a m)) (chainAppend (ℓ m) (cin m) (fun j ↦ x (a m + j))) (cout m),
      ?_, ?_, ?_, ((hcin_ch m).append (hblk_ch m) hj1).append (hcout_ch m) hj2⟩
    · rw [chainAppend_of_lt (by have := hℓ1 m; omega), chainAppend_of_lt (hℓ1 m), hcin0 m]
    · rw [chainAppend_add, hcoutr m]
    · exact chainAppend_mem_CR hj2
        (chainAppend_mem_CR hj1 (hcinCR m) (fun _ _ ↦ hxCR _)) (hcoutCR m)
  have hbridge_ex : ∀ s : ℕ, ∃ d : ℕ → X,
      d 0 = x (B_end s) ∧ d (A (s + 1) - B_end s) = x (A (s + 1)) ∧
      (∀ k ≤ A (s + 1) - B_end s, d k ∈ chainRecurrentSet f) ∧
      IsUniformChain f D (A (s + 1) - B_end s) d := fun s ↦
    exists_exact_bridge_chain_in_CR hkA_pos hM₁_mem
      (show a (mseq s) ≤ b (mseq s) by have := hab_len (mseq s); omega)
      (hℓB (mseq s)) (hr1 (mseq s)) (hrB (mseq s))
      (hℓB (mseq (s + 1))) (hbridge_pad s) (hloop_dvd (mseq s))
      (congrArg Fin.val ((hm_P s).trans (hm_P (s + 1)).symm))
      (hcout0 (mseq s)) (hcoutr (mseq s)) (hcoutCR (mseq s)) (hcout_ch (mseq s))
      (hcin0 (mseq (s + 1))) (hcinℓ (mseq (s + 1))) (hcinCR (mseq (s + 1)))
      (hcin_ch (mseq (s + 1)))
  choose dbr hdbr0 hdbr_end hdbrCR hdbr_ch using hbridge_ex
  let seg : ℕ → ℕ → X := fun s ↦ chainAppend (B_end s - A s) (fun j ↦ x (A s + j)) (dbr s)
  have hseg_join_in : ∀ s : ℕ, x (A s + (B_end s - A s)) = dbr s 0 := fun s ↦ by
    rw [show A s + (B_end s - A s) = B_end s by have := hab_len (mseq s); dsimp [A, B_end]; omega,
      hdbr0 s]
  have hseg0 : ∀ s : ℕ, seg s 0 = x (A s) := fun s ↦ by
    dsimp [seg]
    rw [chainAppend_of_lt (by have := hab_len (mseq s); dsimp [A, B_end]; omega), add_zero]
  have hseg_len : ∀ s : ℕ, (B_end s - A s) + (A (s + 1) - B_end s) = A (s + 1) - A s := fun s ↦ by
    have := hab_len (mseq s); have := hbridge_pad s; dsimp [A, B_end, pad] at *; omega
  have hseg_join : ∀ s : ℕ, seg s (A (s + 1) - A s) = seg (s + 1) 0 := fun s ↦ by
    have lhs_eq : seg s (A (s + 1) - A s) =
        chainAppend (B_end s - A s) (fun j ↦ x (A s + j)) (dbr s) (A (s + 1) - A s) := rfl
    rw [lhs_eq, ← hseg_len s, chainAppend_add, hdbr_end s, (hseg0 (s + 1)).symm]
  have hseg_CR : ∀ s : ℕ, ∀ k ≤ A (s + 1) - A s, seg s k ∈ chainRecurrentSet f := fun s ↦ by
    rw [← hseg_len s]
    exact chainAppend_mem_CR (hseg_join_in s) (fun _ _ ↦ hxCR _) (hdbrCR s)
  have hseg_ch : ∀ s : ℕ, IsUniformChain f D (A (s + 1) - A s) (seg s) := fun s ↦ by
    rw [← hseg_len s]
    exact (hblk_ch (mseq s)).append (hdbr_ch s) (hseg_join_in s)
  obtain ⟨d₀, hd₀_end, hd₀_CR, hd₀_ch⟩ := exists_prefix_chain_in_CR (hM₁_mem M₁ le_rfl)
    ((hℓB (mseq 0)).trans ha0_ge) (hcin0 (mseq 0)) (hcinℓ (mseq 0)) (hcinCR (mseq 0))
    (hcin_ch (mseq 0))
  obtain ⟨w, hwCR, hwPO, hw_eval⟩ := splice_chains_at_strictMono hA_mono hd₀_CR hd₀_ch
    (hd₀_end.trans (hseg0 0).symm) hseg_CR hseg_ch hseg_join
  refine ⟨A, B_end, w, fun s ↦ ?_, fun s ↦ hab_sub (mseq s), hwCR, hwPO, fun s j ⟨hj1, hj2⟩ ↦ ?_⟩
  · have h1 := hab_len (mseq s)
    have h2 : s ≤ mseq s := hm_mono.id_le s
    dsimp [A, B_end]; omega
  · have hj_hi : j ≤ A (s + 1) := by have := hbridge_pad s; dsimp [A, B_end, pad] at *; omega
    rw [hw_eval s j ⟨hj1, hj_hi⟩]
    dsimp only [seg]
    rw [chainAppend_of_le (c₁ := fun k ↦ x (A s + k)) (hseg_join_in s) (by omega)]
    congr 1; omega

/-- On a compact uniform space, if `f : X → X` is continuous, `D ∈ 𝓤 X` is an entourage such that
every global `D`-pseudo-orbit contained in `chainRecurrentSet f` can be `E`-shadowed, `T` is a thick
subset of `ℕ`, and `x : ℕ → X` is a `D`-pseudo-orbit on `T` with all terms in
`chainRecurrentSet f`, then there exist a thick subset `T' ⊆ T` and a point `z : X` that
`E`-shadows `x` on `T'`. -/
theorem exists_thick_subset_uniformShadowsOn_of_chainRecurrent {f : X → X} (hf : Continuous f)
    {E D : Set (X × X)} (hD : D ∈ 𝓤 X)
    (htr : ∀ w : ℕ → X, (∀ i : ℕ, w i ∈ chainRecurrentSet f) →
      IsUniformPseudoOrbit f D w → ∃ z : X, UniformShadows f E z w)
    {T : Set ℕ} (hT : T.IsThick) {x : ℕ → X}
    (hxCR : ∀ i : ℕ, x i ∈ chainRecurrentSet f)
    (hxPO : IsUniformPseudoOrbitOn f D T x) :
    ∃ T' ⊆ T, T'.IsThick ∧ ∃ z : X, UniformShadowsOn f E T' z x := by
  obtain ⟨A, B_end, w, hAB_len, hAB_sub, hwCR, hwPO, hw_eq⟩ :=
    exists_global_pseudoOrbit_matching_thick_blocks hf hD hT hxCR hxPO
  obtain ⟨z, hz⟩ := htr w hwCR hwPO
  let T' : Set ℕ := ⋃ s : ℕ, Set.Icc (A s) (B_end s)
  have hT'_sub : T' ⊆ T := fun j hj ↦ by
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hj
    exact hAB_sub s hs
  have hT'_thick : T'.IsThick := Set.isThick_iff.mpr fun n ↦
    ⟨A n, fun j hj ↦ Set.mem_iUnion.mpr ⟨n, ⟨by omega, by have := hAB_len n; omega⟩⟩⟩
  refine ⟨T', hT'_sub, hT'_thick, z, uniformShadowsOn_iff.mpr fun j hj ↦ ?_⟩
  obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hj
  rw [← hw_eq s j hs]
  exact uniformShadows_iff.mp hz j

/-! ### 3. Topological Shadowing Implies `(ℱ_t, ℱ_t)`-Shadowing -/

/-- On a compact uniform space, every continuous self-map with classical topological shadowing also
has topological `(thickFamily, thickFamily)`-shadowing. -/
theorem HasUniformShadowing.hasUniformFGShadowing_thickFamily {f : X → X} (hf : Continuous f)
    (hsh : HasUniformShadowing f) :
    HasUniformFGShadowing thickFamily thickFamily f := by
  rw [hasUniformFGShadowing_iff]
  intro E hE
  obtain ⟨E', hE', hE'_symm, hE'_comp⟩ := comp_symm_mem_uniformity_sets hE
  obtain ⟨D₀, hD₀, hD₀_sh⟩ := hasUniformShadowing_iff.mp hsh E' hE'
  let D : Set (X × X) := D₀ ∩ E'
  have hD : D ∈ 𝓤 X := Filter.inter_mem hD₀ hE'
  obtain ⟨F, hF, hF_approx⟩ :=
    exists_entourage_thick_pseudoOrbit_approx_in_chainRecurrentSet hf hD
  refine ⟨F, hF, fun T hT x hx ↦ ?_⟩
  obtain ⟨T', _, hT'_thick, y, hyCR, hyPO, hxy⟩ := hF_approx (mem_thickFamily_iff.mp hT) x hx
  obtain ⟨T'', hT''_sub, hT''_thick, z, hz⟩ :=
    exists_thick_subset_uniformShadowsOn_of_chainRecurrent hf hD
      (fun w _ hwPO ↦ hD₀_sh w (hwPO.mono Set.inter_subset_left)) hT'_thick hyCR hyPO
  refine ⟨z, T'', mem_thickFamily_iff.mpr hT''_thick, uniformShadowsOn_iff.mpr fun i hi ↦ ?_⟩
  have hzy : (f^[i] z, y i) ∈ E' := uniformShadowsOn_iff.mp hz i hi
  have hyx : (y i, x i) ∈ E' := SetRel.symm E' (hxy i (hT''_sub hi)).2
  exact hE'_comp (SetRel.prodMk_mem_comp hzy hyx)

end ThickShadowingMain

section MetricThickShadowing

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- On a compact pseudometric space, every continuous self-map with classical metric shadowing also
has metric `(thickFamily, thickFamily)`-shadowing. -/
theorem HasMetricShadowing.hasMetricFGShadowing_thickFamily {f : X → X} (hf : Continuous f)
    (hsh : HasMetricShadowing f) :
    HasMetricFGShadowing thickFamily thickFamily f :=
  hasMetricFGShadowing_iff_hasUniformFGShadowing.mpr
    ((hasMetricShadowing_iff_hasUniformShadowing.mp hsh).hasUniformFGShadowing_thickFamily hf)

end MetricThickShadowing

/-! ### 4. Four-Way Equivalence for Chain-Recurrent Compact Systems -/

section ChainRecurrentEquivalence

variable {X : Type*} [UniformSpace X] [CompactSpace X]

/-- On a compact uniform space, if a continuous self-map `f : X → X` is globally chain recurrent
(`chainRecurrentSet f = Set.univ`), then topological `(singletonUnivFamily,
thickFamily)`-shadowing implies classical topological shadowing. -/
theorem HasUniformFGShadowing.hasUniformShadowing_of_chainRecurrentSet_eq_univ {f : X → X}
    (hf : Continuous f) (hCR : chainRecurrentSet f = Set.univ)
    (hsh : HasUniformFGShadowing singletonUnivFamily thickFamily f) :
    HasUniformShadowing f := by
  refine HasUniformFiniteShadowing.hasUniformShadowing hf (hasUniformFiniteShadowing_iff.mpr ?_)
  intro E hE
  obtain ⟨D₁, hD₁, hD₁_sh⟩ := hasUniformFGShadowing_iff.mp hsh E hE
  obtain ⟨D, hD, hD_open, hD_symm, hD_sub⟩ := exists_isOpen_isSymm_mem_uniformity_subset hD₁
  have hsymm_rel := symmetric_chainRecurrentRel_of_isOpen_isSymm hf hD hD_open hD_symm
  refine ⟨D, hD, fun n c hc ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨c 0, fun i hi ↦ ?_⟩
    rw [Nat.le_zero.mp hi, Function.iterate_zero_apply]
    exact refl_mem_uniformity hE
  · have hmem_CR : ∀ x : X, x ∈ chainRecurrentSet f := fun x ↦ hCR.symm ▸ Set.mem_univ x
    have hrel_fwd : ChainRecurrentRel f D ⟨c 0, hmem_CR (c 0)⟩ ⟨c n, hmem_CR (c n)⟩ :=
      chainRecurrentRel_iff.mpr (isUniformChainInFromTo_iff.mpr
        ⟨n, c, hn_pos, rfl, rfl, fun i _ ↦ hmem_CR (c i), hc⟩)
    obtain ⟨m, c', hm_pos, hc'0, hc'm, _, hc'⟩ :=
      isUniformChainInFromTo_iff.mp (chainRecurrentRel_iff.mp (hsymm_rel.symm _ _ hrel_fwd))
    let P : ℕ := n + m
    have hP_pos : 0 < P := Nat.add_pos_left hn_pos m
    let d : ℕ → X := chainAppend n c c'
    have hd_ch : IsUniformChain f D P d := hc.append hc' hc'0.symm
    have hd_loop : d P = d 0 := by
      dsimp only [d, P]
      rw [chainAppend_add, hc'm, chainAppend_of_lt hn_pos]
    let z : ℕ → X := fun i ↦ d (i % P)
    have hz_po : IsUniformPseudoOrbitOn f D₁ Set.univ z :=
      ((hd_ch.periodicPseudoOrbit hP_pos hd_loop).mono hD_sub).isUniformPseudoOrbitOn Set.univ
    obtain ⟨w, T, hT_mem, hw⟩ :=
      hD₁_sh Set.univ (mem_singletonUnivFamily_iff.mpr rfl) z hz_po
    obtain ⟨a, ha⟩ := Set.isThick_iff.mp (mem_thickFamily_iff.mp hT_mem) (P + n + 1)
    let k : ℕ := a / P + 1
    let N : ℕ := k * P
    have hmod_lt : a % P < P := Nat.mod_lt a hP_pos
    have hdiv := Nat.div_add_mod a P
    have haN : a ≤ N ∧ N ≤ a + P := by
      dsimp [N, k]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / P) P]
      omega
    refine ⟨f^[N] w, fun j hj ↦ ?_⟩
    have hNj_mem : N + j ∈ T := by
      rw [show N + j = a + (N + j - a) by omega]
      exact ha (N + j - a) (by omega)
    have hz_eval : z (N + j) = c j := by
      have hj_lt : j < P := by dsimp [P]; omega
      dsimp only [z, N]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj_lt]
      exact chainAppend_of_le hc'0.symm hj
    rw [← Function.iterate_add_apply, Nat.add_comm j N, ← hz_eval]
    exact uniformShadowsOn_iff.mp hw (N + j) hNj_mem

/-- Four-way equivalence for globally chain-recurrent compact dynamical systems: if `f : X → X` is
continuous on a compact uniform space `X` and `chainRecurrentSet f = Set.univ`, then classical
topological shadowing, topological `(𝒟, ℱ_t)`-shadowing, topological `(ℱ_t, ℱ_t)`-shadowing, and
topological `({ℕ}, ℱ_t)`-shadowing are all equivalent. -/
theorem hasUniformShadowing_tfae_of_chainRecurrentSet_eq_univ {f : X → X} (hf : Continuous f)
    (hCR : chainRecurrentSet f = Set.univ) :
    List.TFAE [
      HasUniformShadowing f,
      HasUniformFGShadowing densityOneFamily thickFamily f,
      HasUniformFGShadowing thickFamily thickFamily f,
      HasUniformFGShadowing singletonUnivFamily thickFamily f
    ] := by
  tfae_have 1 → 3 := fun h ↦ h.hasUniformFGShadowing_thickFamily hf
  tfae_have 3 → 2 := fun h ↦ h.mono densityOneFamily_subset_thickFamily Subset.rfl
  tfae_have 2 → 4 := fun h ↦ h.mono singletonUnivFamily_subset_densityOneFamily Subset.rfl
  tfae_have 4 → 1 := fun h ↦ h.hasUniformShadowing_of_chainRecurrentSet_eq_univ hf hCR
  tfae_finish

/-- Equivalence of classical topological shadowing and topological `(𝒟, ℱ_t)`-shadowing for a
continuous self-map with `chainRecurrentSet f = Set.univ` on a compact uniform space. -/
theorem hasUniformShadowing_iff_hasUniformFGShadowing_densityOne_thick {f : X → X}
    (hf : Continuous f) (hCR : chainRecurrentSet f = Set.univ) :
    HasUniformShadowing f ↔ HasUniformFGShadowing densityOneFamily thickFamily f :=
  (hasUniformShadowing_tfae_of_chainRecurrentSet_eq_univ hf hCR).out 1 2

/-- Equivalence of classical topological shadowing and topological `(ℱ_t, ℱ_t)`-shadowing for a
continuous self-map with `chainRecurrentSet f = Set.univ` on a compact uniform space. -/
theorem hasUniformShadowing_iff_hasUniformFGShadowing_thick_thick {f : X → X}
    (hf : Continuous f) (hCR : chainRecurrentSet f = Set.univ) :
    HasUniformShadowing f ↔ HasUniformFGShadowing thickFamily thickFamily f :=
  (hasUniformShadowing_tfae_of_chainRecurrentSet_eq_univ hf hCR).out 1 3

/-- Equivalence of classical topological shadowing and topological `({ℕ}, ℱ_t)`-shadowing for a
continuous self-map with `chainRecurrentSet f = Set.univ` on a compact uniform space. -/
theorem hasUniformShadowing_iff_hasUniformFGShadowing_singletonUniv_thick {f : X → X}
    (hf : Continuous f) (hCR : chainRecurrentSet f = Set.univ) :
    HasUniformShadowing f ↔ HasUniformFGShadowing singletonUnivFamily thickFamily f :=
  (hasUniformShadowing_tfae_of_chainRecurrentSet_eq_univ hf hCR).out 1 4

end ChainRecurrentEquivalence

section MetricChainRecurrentEquivalence

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- Metric-space specialization of `hasUniformShadowing_tfae_of_chainRecurrentSet_eq_univ`
for globally chain-recurrent continuous self-maps on compact pseudometric spaces. -/
theorem hasMetricShadowing_tfae_of_chainRecurrentSet_eq_univ {f : X → X} (hf : Continuous f)
    (hCR : chainRecurrentSet f = Set.univ) :
    List.TFAE [
      HasMetricShadowing f,
      HasMetricFGShadowing densityOneFamily thickFamily f,
      HasMetricFGShadowing thickFamily thickFamily f,
      HasMetricFGShadowing singletonUnivFamily thickFamily f
    ] := by
  have htfae := hasUniformShadowing_tfae_of_chainRecurrentSet_eq_univ hf hCR
  tfae_have 1 ↔ 2 := by
    rw [hasMetricShadowing_iff_hasUniformShadowing, hasMetricFGShadowing_iff_hasUniformFGShadowing]
    exact htfae.out 1 2
  tfae_have 1 ↔ 3 := by
    rw [hasMetricShadowing_iff_hasUniformShadowing, hasMetricFGShadowing_iff_hasUniformFGShadowing]
    exact htfae.out 1 3
  tfae_have 1 ↔ 4 := by
    rw [hasMetricShadowing_iff_hasUniformShadowing, hasMetricFGShadowing_iff_hasUniformFGShadowing]
    exact htfae.out 1 4
  tfae_finish

/-- Equivalence of metric shadowing and metric `(𝒟, ℱ_t)`-shadowing on a compact pseudometric space
when `chainRecurrentSet f = Set.univ`. -/
theorem hasMetricShadowing_iff_hasMetricFGShadowing_densityOne_thick {f : X → X}
    (hf : Continuous f) (hCR : chainRecurrentSet f = Set.univ) :
    HasMetricShadowing f ↔ HasMetricFGShadowing densityOneFamily thickFamily f :=
  (hasMetricShadowing_tfae_of_chainRecurrentSet_eq_univ hf hCR).out 1 2

/-- Equivalence of metric shadowing and metric `(ℱ_t, ℱ_t)`-shadowing on a compact pseudometric
space when `chainRecurrentSet f = Set.univ`. -/
theorem hasMetricShadowing_iff_hasMetricFGShadowing_thick_thick {f : X → X}
    (hf : Continuous f) (hCR : chainRecurrentSet f = Set.univ) :
    HasMetricShadowing f ↔ HasMetricFGShadowing thickFamily thickFamily f :=
  (hasMetricShadowing_tfae_of_chainRecurrentSet_eq_univ hf hCR).out 1 3

/-- Equivalence of metric shadowing and metric `({ℕ}, ℱ_t)`-shadowing on a compact pseudometric
space when `chainRecurrentSet f = Set.univ`. -/
theorem hasMetricShadowing_iff_hasMetricFGShadowing_singletonUniv_thick {f : X → X}
    (hf : Continuous f) (hCR : chainRecurrentSet f = Set.univ) :
    HasMetricShadowing f ↔ HasMetricFGShadowing singletonUnivFamily thickFamily f :=
  (hasMetricShadowing_tfae_of_chainRecurrentSet_eq_univ hf hCR).out 1 4

end MetricChainRecurrentEquivalence

/-! ### 5. Infinite Compact Hausdorff Positive and Negative Witnesses -/

section IntendedDomainWitnesses

private def cantorCylinder (N : ℕ) : Set ((ℕ → Bool) × (ℕ → Bool)) :=
  {p | ∀ k < N, p.1 k = p.2 k}

private lemma cantorCylinder_mem_uniformity (N : ℕ) : cantorCylinder N ∈ 𝓤 (ℕ → Bool) := by
  have heq : cantorCylinder N = ⋂ k ∈ Finset.range N,
      (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ (p.1 k, p.2 k)) ⁻¹' SetRel.id := by
    ext ⟨x, y⟩
    simp [cantorCylinder, SetRel.mem_id]
  rw [heq]
  refine (Filter.biInter_finset_mem (Finset.range N)).mpr fun k _ ↦ ?_
  rw [Pi.uniformity]
  exact Filter.mem_iInf_of_mem k (Filter.preimage_mem_comap (Filter.mem_principal_self SetRel.id))

private lemma exists_cantorCylinder_subset {E : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hE : E ∈ 𝓤 (ℕ → Bool)) : ∃ N : ℕ, cantorCylinder N ⊆ E := by
  rw [Pi.uniformity, Filter.mem_iInf] at hE
  obtain ⟨I, hIfin, U, hU, rfl⟩ := hE
  refine ⟨hIfin.toFinset.sup id + 1, fun p hp ↦ Set.mem_iInter.mpr fun i ↦ ?_⟩
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp (hU i)
  refine hVU ?_
  have hlt : (i : ℕ) < hIfin.toFinset.sup id + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (hIfin.mem_toFinset.mpr i.2))
  have heq : p.1 i = p.2 i := hp i hlt
  change (p.1 i, p.2 i) ∈ V
  rw [heq]
  exact refl_mem_uniformity hV

private lemma cantorShift_iterate_apply (z : ℕ → Bool) (i : ℕ) :
    ∀ k : ℕ, ((fun (x : ℕ → Bool) (m : ℕ) ↦ x (m + 1))^[i] z) k = z (i + k) := by
  induction i with
  | zero => intro k; simp
  | succ i ih =>
    intro k
    rw [Function.iterate_succ_apply', ih (k + 1)]
    congr 1
    omega

/-- The one-sided shift `x ↦ (k ↦ x (k + 1))` on the infinite compact Hausdorff Cantor space
`ℕ → Bool` has classical topological shadowing. -/
theorem hasUniformShadowing_cantorShift :
    HasUniformShadowing (fun (x : ℕ → Bool) (k : ℕ) ↦ x (k + 1)) := by
  rw [hasUniformShadowing_iff]
  intro E hE
  obtain ⟨N, hN⟩ := exists_cantorCylinder_subset hE
  refine ⟨cantorCylinder (N + 1), cantorCylinder_mem_uniformity (N + 1), fun x hx ↦ ?_⟩
  let z : ℕ → Bool := fun i ↦ x i 0
  have hdiag : ∀ k ≤ N, ∀ i : ℕ, x (i + k) 0 = x i k := by
    intro k
    induction k with
    | zero => intro _ i; rfl
    | succ k ih =>
      intro hk i
      have hstep : x i (k + 1) = x (i + 1) k :=
        isUniformPseudoOrbit_iff.mp hx i k (by omega)
      calc x (i + (k + 1)) 0 = x ((i + 1) + k) 0 := by congr 1; omega
        _ = x (i + 1) k := ih (Nat.le_of_succ_le hk) (i + 1)
        _ = x i (k + 1) := hstep.symm
  refine ⟨z, uniformShadows_iff.mpr fun i ↦ hN fun k hk ↦ ?_⟩
  dsimp only
  rw [cantorShift_iterate_apply]
  exact hdiag k (Nat.le_of_lt hk) i

/-- The one-sided shift `x ↦ (k ↦ x (k + 1))` on `ℕ → Bool` is topologically chain mixing. -/
theorem isChainMixingUniform_cantorShift :
    IsChainMixingUniform (fun (x : ℕ → Bool) (k : ℕ) ↦ x (k + 1)) := by
  rw [isChainMixingUniform_iff]
  intro x y D hD
  obtain ⟨M, hM⟩ := exists_cantorCylinder_subset hD
  refine ⟨M + 1, Nat.succ_pos M, fun n hn ↦ ?_⟩
  let shift : (ℕ → Bool) → (ℕ → Bool) := fun u k ↦ u (k + 1)
  let z : ℕ → Bool := fun k ↦ if k < n then x k else y (k - n)
  let c : ℕ → (ℕ → Bool) := fun i ↦
    if i = 0 then x else if i = n then y else shift^[i] z
  have hn0 : n ≠ 0 := by omega
  have hsh_n : shift^[n] z = y := by
    ext k
    rw [cantorShift_iterate_apply]
    have hnot : ¬ (n + k < n) := by omega
    simp [z, hnot]
  refine ⟨c, by simp [c], by simp [c, hn0], isUniformChain_iff.mpr fun i hi ↦ hM fun k hk ↦ ?_⟩
  dsimp only
  by_cases hi0 : i = 0
  · subst hi0
    have h1 : c 0 (k + 1) = x (k + 1) := by simp [c]
    have h2 : c (0 + 1) k = z (k + 1) := by
      by_cases hn1 : (1 : ℕ) = n
      · omega
      · simp [c, hn1, shift]
    have hkn : k + 1 < n := by omega
    rw [h1, h2]
    simp [z, hkn]
  · by_cases hi1 : i + 1 = n
    · have hci : c i = shift^[i] z := by simp [c, hi0, (show i ≠ n by omega)]
      have hci1 : c (i + 1) = y := by simp [c, hi1, hn0]
      have hsh_i : shift (shift^[i] z) = y := by
        rw [← Function.iterate_succ_apply' shift, Nat.succ_eq_add_one, hi1, hsh_n]
      change shift (c i) k = c (i + 1) k
      rw [hci, hci1]
      exact congrFun hsh_i k
    · have hci : c i = shift^[i] z := by simp [c, hi0, (show i ≠ n by omega)]
      have hci1 : c (i + 1) = shift^[i + 1] z := by simp [c, hi1]
      change shift (c i) k = c (i + 1) k
      rw [hci, hci1, Function.iterate_succ_apply' shift]

/-- The identity map on the compact connected unit interval `Set.Icc (0 : ℝ) 1` is topologically
chain mixing. -/
theorem isChainMixingUniform_id_unitInterval :
    IsChainMixingUniform (id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) := by
  rw [isChainMixingUniform_iff]
  intro x y D hD
  obtain ⟨δ, hδ, hδD⟩ := Metric.mem_uniformity_dist.mp hD
  let N : ℕ := Nat.floor (1 / δ) + 2
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  refine ⟨N, hN1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hstep_lt : (1 : ℝ) / (n : ℝ) < δ := by
    have hfl : 1 / δ < (n : ℝ) := by
      have h1 : 1 / δ < (Nat.floor (1 / δ) : ℝ) + 1 := Nat.lt_floor_add_one (1 / δ)
      have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      dsimp [N] at h2
      push_cast at h2
      linarith
    rw [div_lt_iff₀ hn_pos]
    rw [div_lt_iff₀ hδ] at hfl
    linarith
  let pt : ℕ → Set.Icc (0 : ℝ) 1 := fun i ↦
    if hi : i ≤ n then
      ⟨(1 - (i : ℝ) / (n : ℝ)) * x.1 + ((i : ℝ) / (n : ℝ)) * y.1,
        ⟨by
          have h0 : 0 ≤ (i : ℝ) / (n : ℝ) := by positivity
          have h1 : (i : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hi)
          nlinarith [x.2.1, y.2.1],
         by
          have h0 : 0 ≤ (i : ℝ) / (n : ℝ) := by positivity
          have h1 : (i : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hi)
          nlinarith [x.2.2, y.2.2]⟩⟩
    else y
  refine ⟨pt, ?_, ?_, isUniformChain_iff.mpr fun i hi ↦ hδD ?_⟩
  · ext; simp [pt]
  · ext; simp [pt, div_self hn_ne]
  · have hi0 : i ≤ n := Nat.le_of_lt hi
    have hi1 : i + 1 ≤ n := hi
    change dist (pt i).1 (pt (i + 1)).1 < δ
    rw [Real.dist_eq]
    have hdiff : (pt i).1 - (pt (i + 1)).1 = (x.1 - y.1) / (n : ℝ) := by
      simp only [pt, hi0, hi1, ↓reduceDIte]
      push_cast
      ring
    rw [hdiff, abs_div, abs_of_pos hn_pos]
    have habs : |x.1 - y.1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right habs hn_pos.le) hstep_lt

/-- The identity map on `Set.Icc (0 : ℝ) 1` does not have topological finite shadowing. -/
theorem not_hasUniformFiniteShadowing_id_unitInterval :
    ¬ HasUniformFiniteShadowing (id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) := by
  intro hfin
  let E : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) := {p | dist p.1 p.2 < 1 / 4}
  obtain ⟨D, hD, hDfin⟩ := hasUniformFiniteShadowing_iff.mp hfin E
    (Metric.dist_mem_uniformity (by norm_num))
  obtain ⟨δ, hδ, hδD⟩ := Metric.mem_uniformity_dist.mp hD
  let n : ℕ := Nat.floor (1 / δ) + 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by dsimp [n]; omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hstep_lt : (1 : ℝ) / (n : ℝ) < δ := by
    have hfl : 1 / δ < (n : ℝ) := by
      have h1 : 1 / δ < (Nat.floor (1 / δ) : ℝ) + 1 := Nat.lt_floor_add_one (1 / δ)
      dsimp [n]
      push_cast
      linarith
    rw [div_lt_iff₀ hn_pos]
    rw [div_lt_iff₀ hδ] at hfl
    linarith
  let c : ℕ → Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨min ((i : ℝ) / (n : ℝ)) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hc : IsUniformChain (id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) D n c := by
    refine isUniformChain_iff.mpr fun i hi ↦ hδD ?_
    change dist (c i).1 (c (i + 1)).1 < δ
    rw [Real.dist_eq]
    have hmin0 : min ((i : ℝ) / (n : ℝ)) 1 = (i : ℝ) / (n : ℝ) :=
      min_eq_left ((div_le_one hn_pos).mpr (Nat.cast_le.mpr (Nat.le_of_lt hi)))
    have hmin1 : min (((i + 1 : ℕ) : ℝ) / (n : ℝ)) 1 = ((i + 1 : ℕ) : ℝ) / (n : ℝ) :=
      min_eq_left ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hi))
    have hdiff : (c i).1 - (c (i + 1)).1 = -(1 / (n : ℝ)) := by
      change min ((i : ℝ) / (n : ℝ)) 1 - min (((i + 1 : ℕ) : ℝ) / (n : ℝ)) 1 = -(1 / (n : ℝ))
      rw [hmin0, hmin1]
      push_cast
      ring
    rw [hdiff, abs_neg, abs_of_pos (one_div_pos.mpr hn_pos)]
    exact hstep_lt
  obtain ⟨y, hy⟩ := hDfin n c hc
  have hy0 : dist ((id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)^[0] y) (c 0) < 1 / 4 :=
    hy 0 (Nat.zero_le n)
  have hyn : dist ((id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)^[n] y) (c n) < 1 / 4 :=
    hy n le_rfl
  simp only [Function.iterate_id, id_eq, Subtype.dist_eq, Real.dist_eq] at hy0 hyn
  have hc0_val : (c 0).1 = 0 := by dsimp [c]; rw [Nat.cast_zero, zero_div, min_eq_left zero_le_one]
  have hcn_val : (c n).1 = 1 := by dsimp [c]; rw [div_self hn_ne, min_self]
  rw [hc0_val] at hy0
  rw [hcn_val] at hyn
  have h1 := (abs_lt.mp hy0).2
  have h2 := (abs_lt.mp hyn).1
  linarith

/-- The identity map on `Set.Icc (0 : ℝ) 1` does not have classical topological shadowing. -/
theorem not_hasUniformShadowing_id_unitInterval :
    ¬ HasUniformShadowing (id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) :=
  fun h ↦ not_hasUniformFiniteShadowing_id_unitInterval h.hasUniformFiniteShadowing

/-- The one-sided shift `x ↦ (k ↦ x (k + 1))` on the infinite compact Hausdorff Cantor space
`ℕ → Bool` is surjective. -/
theorem surjective_cantorShift :
    Function.Surjective (fun (x : ℕ → Bool) (k : ℕ) ↦ x (k + 1)) := fun y ↦
  ⟨fun k ↦ match k with | 0 => false | m + 1 => y m, funext fun _ ↦ rfl⟩

/-- Every point of the Cantor space `ℕ → Bool` is chain recurrent under the one-sided shift. -/
theorem chainRecurrentSet_cantorShift_eq_univ :
    chainRecurrentSet (fun (x : ℕ → Bool) (k : ℕ) ↦ x (k + 1)) = Set.univ :=
  isChainMixingUniform_cantorShift.isChainTransitiveUniform.chainRecurrentSet_eq_univ

/-- The one-sided shift on `ℕ → Bool` has topological `(𝒟, ℱ_t)`-shadowing. -/
theorem hasUniformFGShadowing_densityOne_thick_cantorShift :
    HasUniformFGShadowing densityOneFamily thickFamily
      (fun (x : ℕ → Bool) (k : ℕ) ↦ x (k + 1)) :=
  (hasUniformShadowing_iff_hasUniformFGShadowing_densityOne_thick
    (continuous_pi fun k ↦ continuous_apply (k + 1))
    chainRecurrentSet_cantorShift_eq_univ).mp hasUniformShadowing_cantorShift

/-- The one-sided shift on `ℕ → Bool` has topological `(ℱ_t, ℱ_t)`-shadowing. -/
theorem hasUniformFGShadowing_thick_thick_cantorShift :
    HasUniformFGShadowing thickFamily thickFamily
      (fun (x : ℕ → Bool) (k : ℕ) ↦ x (k + 1)) :=
  hasUniformShadowing_cantorShift.hasUniformFGShadowing_thickFamily
    (continuous_pi fun k ↦ continuous_apply (k + 1))

/-- The one-sided shift on `ℕ → Bool` has topological `({ℕ}, ℱ_t)`-shadowing. -/
theorem hasUniformFGShadowing_singletonUniv_thick_cantorShift :
    HasUniformFGShadowing singletonUnivFamily thickFamily
      (fun (x : ℕ → Bool) (k : ℕ) ↦ x (k + 1)) :=
  (hasUniformShadowing_iff_hasUniformFGShadowing_singletonUniv_thick
    (continuous_pi fun k ↦ continuous_apply (k + 1))
    chainRecurrentSet_cantorShift_eq_univ).mp hasUniformShadowing_cantorShift

/-- Every point of the compact connected unit interval `Set.Icc (0 : ℝ) 1` is chain recurrent under
the identity map. -/
theorem chainRecurrentSet_id_unitInterval_eq_univ :
    chainRecurrentSet (id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) = Set.univ :=
  isChainMixingUniform_id_unitInterval.isChainTransitiveUniform.chainRecurrentSet_eq_univ

/-- The identity map on `Set.Icc (0 : ℝ) 1` does not have topological `({ℕ}, ℱ_t)`-shadowing, even
though `chainRecurrentSet id = Set.univ`. -/
theorem not_hasUniformFGShadowing_singletonUniv_thick_id_unitInterval :
    ¬ HasUniformFGShadowing singletonUnivFamily thickFamily
      (id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) :=
  fun h ↦ not_hasUniformShadowing_id_unitInterval
    (h.hasUniformShadowing_of_chainRecurrentSet_eq_univ
      continuous_id chainRecurrentSet_id_unitInterval_eq_univ)

/-- The identity map on `Set.Icc (0 : ℝ) 1` does not have topological `(𝒟, ℱ_t)`-shadowing. -/
theorem not_hasUniformFGShadowing_densityOne_thick_id_unitInterval :
    ¬ HasUniformFGShadowing densityOneFamily thickFamily
      (id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) :=
  fun h ↦ not_hasUniformShadowing_id_unitInterval
    ((hasUniformShadowing_iff_hasUniformFGShadowing_densityOne_thick
      continuous_id chainRecurrentSet_id_unitInterval_eq_univ).mpr h)

/-- The identity map on `Set.Icc (0 : ℝ) 1` does not have topological `(ℱ_t, ℱ_t)`-shadowing. -/
theorem not_hasUniformFGShadowing_thick_thick_id_unitInterval :
    ¬ HasUniformFGShadowing thickFamily thickFamily
      (id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) :=
  fun h ↦ not_hasUniformShadowing_id_unitInterval
    ((hasUniformShadowing_iff_hasUniformFGShadowing_thick_thick
      continuous_id chainRecurrentSet_id_unitInterval_eq_univ).mpr h)

end IntendedDomainWitnesses

end

end Papers.arxiv_2507_03982
