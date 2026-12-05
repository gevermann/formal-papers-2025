module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Li, Weichan Liu, Bjarne Schülke,
   Wanting Sun, "Infinitely many accumulation points of codegree Turán densities",
   arXiv:2502.13485, https://arxiv.org/abs/2502.13485. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Papers.arxiv_2502_13485.Defs
public import Papers.arxiv_2502_13485.CodegreeTuran

import Mathlib.Algebra.GCDMonoid.Finset
import Papers.arxiv_2502_13485.Sampling
import Papers.arxiv_2502_13485.Supersaturation

/-!
# Upper Bounds on Codegree Turán Densities of `k`-Uniform Zycles

This module establishes the upper-bound and divisibility-monotonicity estimates for the codegree
Turán densities of `k`-uniform zycles `zycle k l`:

1. **Zycle homomorphisms from large minimum codegree**: `exists_zycle_isHom_of_minCodegree_ge`
   extracts a zycle homomorphism `(zycle k s).IsHom K φ` of length `2 ≤ s ≤ M.choose (k - 1)` from
   any `k`-uniform hypergraph `K` on `M ≥ k` vertices with `minCodegree K ≥ k - 1`.
2. **Arbitrarily small codegree Turán densities for zycles**: `lem_zyclesupper` combines
   Mubayi–Zhao subset-sampling concentration (`exists_powersetCard_induce_codegree_ge`), finite
   family codegree supersaturation (`prop_supersaturation`), and least-common-multiple length
   synchronization to find `l ≥ 2` with `singleCodegreeTuranDensity (zycle k l) ≤ d` for any
   `d ∈ (0, 1]` and `k ≥ 3`.
3. **Multiple-length monotonicity**: `singleCodegreeTuranDensity_zycle_mul_le` proves
   `γ(Z_{m ⋅ l}^{(k)}) ≤ γ(Z_l^{(k)})` for `2 ≤ k`, `2 ≤ l`, and `1 ≤ m`.

## Main declarations

- `Papers.arxiv_2502_13485.exists_zycle_isHom_of_minCodegree_ge`
- `Papers.arxiv_2502_13485.lem_zyclesupper`
- `Papers.arxiv_2502_13485.singleCodegreeTuranDensity_zycle_mul_le`

## Source correspondence

All references below refer to `main.tex`
(`arXiv:2502.13485`, 2026-02-03):

- Section 2 (`\label{lem:zyclesupper}`, lines 675–679): `exists_zycle_isHom_of_minCodegree_ge`,
  `lem_zyclesupper`.
- Section 3 (lines 732–734, `γ(Z_{m ⋅ ℓ}^{(k)}) ≤ γ(Z_ℓ^{(k)})`):
  `singleCodegreeTuranDensity_zycle_mul_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_13485

open Finset Filter TauCeti TauCeti.UniformHypergraph

/-! ### Auxiliary embedding and binomial helpers -/

section Helpers

private lemma embeds_trans {k : ℕ} {U V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : UniformHypergraph k U} {G : UniformHypergraph k V} {H : UniformHypergraph k W}
    (h₁ : F.Embeds G) (h₂ : G.Embeds H) : F.Embeds H := by
  rcases embeds_iff.mp h₁ with ⟨_, hf⟩
  rcases embeds_iff.mp h₂ with ⟨_, hg⟩
  exact (hg.comp hf).embeds

private lemma two_le_choose_sub_one {k M : ℕ} (hk : 3 ≤ k) (hM : 2 * k ≤ M) :
    2 ≤ M.choose (k - 1) := by
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - 1 ≠ 0)
  rw [hm', hr', Nat.choose_succ_succ]
  have h1 : 1 ≤ m'.choose r' := Nat.choose_pos (by omega)
  have h2 : 1 ≤ m'.choose r'.succ := Nat.choose_pos (by omega)
  omega

private lemma zycle_embeds_blowup_of_dvd {k l s M : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s) (hl : 1 ≤ l)
    (hdvd : s ∣ l) {K : UniformHypergraph k (Fin M)} {φ : Fin s × Fin (k - 1) → Fin M}
    (hφ : (zycle k s).IsHom K φ) :
    (zycle k l).Embeds (blowup K (l * (k - 1))) := by
  rcases dvd_iff_exists_eq_mul_left.mp hdvd with ⟨m, rfl⟩
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    subst hm_zero
    simp at hl
  have h1 : (zycle k (m * s)).Embeds (blowup (zycle k s) m) :=
    zycle_embeds_blowup_mul hk hs hm
  have hhom : (blowup (zycle k s) m).IsHom K (φ ∘ Prod.fst) :=
    hφ.comp isHom_blowup_fst
  have h2 : (blowup (zycle k s) m).Embeds
      (blowup K (Fintype.card ((Fin s × Fin (k - 1)) × Fin m))) :=
    embeds_blowup_of_isHom hhom
  have hcard : Fintype.card ((Fin s × Fin (k - 1)) × Fin m) ≤ (m * s) * (k - 1) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]
    exact le_of_eq (by ring)
  have h3 : (blowup K (Fintype.card ((Fin s × Fin (k - 1)) × Fin m))).Embeds
      (blowup K ((m * s) * (k - 1))) :=
    blowup_embeds_mono hcard
  exact embeds_trans h1 (embeds_trans h2 h3)

end Helpers

/-! ### Zycle homomorphisms from large minimum codegree -/

/-- If `2 ≤ k ≤ M` and a `k`-uniform hypergraph `K` on `Fin M` satisfies `k - 1 ≤ minCodegree K`,
then there exist `s` with `2 ≤ s ≤ M.choose (k - 1)` and a hypergraph homomorphism
`φ : Fin s × Fin (k - 1) → Fin M` from `zycle k s` into `K`. -/
theorem exists_zycle_isHom_of_minCodegree_ge {k M : ℕ} (hk : 2 ≤ k) (hM : k ≤ M)
    {K : UniformHypergraph k (Fin M)} (hmin : k - 1 ≤ minCodegree K) :
    ∃ s : ℕ, 2 ≤ s ∧ s ≤ M.choose (k - 1) ∧
      ∃ φ : Fin s × Fin (k - 1) → Fin M, (zycle k s).IsHom K φ := by
  classical
  let P : Finset (Finset (Fin M)) := (univ : Finset (Fin M)).powersetCard (k - 1)
  have hP_card : Fintype.card ↥P = M.choose (k - 1) := by
    rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
  have hP_ne : P.Nonempty := by
    rw [powersetCard_nonempty, card_univ, Fintype.card_fin]
    omega
  have hnext_ex : ∀ S : ↥P, ∃ T : Finset (Fin M),
      T ⊆ coneighborhood K S.1 ∧ #T = k - 1 := by
    intro S
    have hScard : #S.1 = k - 1 := (mem_powersetCard.mp S.2).2
    have hcard_le : k - 1 ≤ #(coneighborhood K S.1) := by
      rw [card_coneighborhood_eq_codegree (by omega) hScard]
      exact hmin.trans (minCodegree_le_codegree hScard)
    exact Finset.exists_subset_card_eq hcard_le
  let next : ↥P → ↥P := fun S ↦
    ⟨(hnext_ex S).choose, mem_powersetCard.mpr ⟨subset_univ _, (hnext_ex S).choose_spec.2⟩⟩
  have hnext_sub : ∀ S : ↥P, (next S).1 ⊆ coneighborhood K S.1 :=
    fun S ↦ (hnext_ex S).choose_spec.1
  have hnext_ne : ∀ S : ↥P, next S ≠ S := by
    intro S hEq
    have hScard : #S.1 = k - 1 := (mem_powersetCard.mp S.2).2
    have hSpos : 0 < #S.1 := by omega
    obtain ⟨v, hv⟩ := card_pos.mp hSpos
    have hv_next : v ∈ (next S).1 := by rwa [hEq]
    exact notMem_coneighborhood_of_mem hScard hv (hnext_sub S hv_next)
  rcases hP_ne with ⟨S₀_val, hS₀_mem⟩
  let S₀ : ↥P := ⟨S₀_val, hS₀_mem⟩
  have hcard_lt : Fintype.card ↥P < Fintype.card (Fin (M.choose (k - 1) + 1)) := by
    rw [hP_card, Fintype.card_fin]
    omega
  obtain ⟨i₁, i₂, hi_ne, hi_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (M.choose (k - 1) + 1) ↦ next^[t.val] S₀)
      hcard_lt
  have hpair : ∃ a b : ℕ, a < b ∧ b ≤ M.choose (k - 1) ∧ next^[b] S₀ = next^[a] S₀ := by
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hi_ne) with hlt | hlt
    · exact ⟨i₁.val, i₂.val, hlt, Nat.lt_succ_iff.mp i₂.isLt, hi_eq.symm⟩
    · exact ⟨i₂.val, i₁.val, hlt, Nat.lt_succ_iff.mp i₁.isLt, hi_eq⟩
  rcases hpair with ⟨a, b, hab, hb_le, hiter_eq⟩
  let s : ℕ := b - a
  have hs_le : s ≤ M.choose (k - 1) := (Nat.sub_le b a).trans hb_le
  have hs_ne_one : s ≠ 1 := by
    intro hs1
    have hb_eq : b = a + 1 := by omega
    rw [hb_eq, Function.iterate_succ_apply'] at hiter_eq
    exact hnext_ne (next^[a] S₀) hiter_eq
  have hs2 : 2 ≤ s := by omega
  let seq : ℕ → ↥P := fun t ↦ next^[a + t] S₀
  have hseq_succ : ∀ t : ℕ, seq (t + 1) = next (seq t) := fun t ↦ by
    dsimp only [seq]
    rw [← add_assoc, Function.iterate_succ_apply']
  have hseq_period : ∀ t : ℕ, seq (t + s) = seq t := fun t ↦ by
    dsimp only [seq]
    calc next^[a + (t + s)] S₀
        = next^[t + (a + s)] S₀ := by rw [add_comm a (t + s), add_comm t (a + s)]; ring_nf
      _ = next^[t] (next^[a + s] S₀) := Function.iterate_add_apply next t (a + s) S₀
      _ = next^[t] (next^[b] S₀) := by rw [show a + s = b by omega]
      _ = next^[t] (next^[a] S₀) := by rw [hiter_eq]
      _ = next^[t + a] S₀ := (Function.iterate_add_apply next t a S₀).symm
      _ = next^[a + t] S₀ := by rw [add_comm]
  have hseq_mul : ∀ q r : ℕ, seq (q * s + r) = seq r := fun q r ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, add_assoc, add_comm s r, ← add_assoc, hseq_period, ih]
  have hseq_mod : ∀ t : ℕ, seq (t % s) = seq t := fun t ↦ by
    conv_rhs => rw [← Nat.div_add_mod t s, mul_comm s (t / s), hseq_mul]
  have hseq_zycleSucc : ∀ i : Fin s, seq (zycleSucc i).val = next (seq i.val) := fun i ↦ by
    rw [val_zycleSucc, hseq_mod, hseq_succ]
  let equivAt : ∀ i : Fin s, Fin (k - 1) ≃ ↥((seq i.val).1) := fun i ↦
    (((seq i.val).1).equivFinOfCardEq (mem_powersetCard.mp (seq i.val).2).2).symm
  let φ : Fin s × Fin (k - 1) → Fin M := fun p ↦ (equivAt p.1 p.2).1
  refine ⟨s, hs2, hs_le, φ, isHom_iff.mpr fun e he ↦ ?_⟩
  rcases (mem_edges_zycle_iff hk hs2).mp he with ⟨i, j₀, rfl⟩
  rw [zycleEdge_def, image_insert, image_image]
  have himg : ((univ : Finset (Fin (k - 1))).image (φ ∘ fun j ↦ (i, j))) = (seq i.val).1 := by
    ext v
    simp only [mem_image, mem_univ, true_and, Function.comp_apply, φ]
    refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ (equivAt i j).2, fun hv ↦ ?_⟩
    exact ⟨(equivAt i).symm ⟨v, hv⟩, by simp⟩
  rw [himg, ← mem_coneighborhood_iff]
  have hmem_next : φ (zycleSucc i, j₀) ∈ (next (seq i.val)).1 := by
    rw [← hseq_zycleSucc i]
    exact (equivAt (zycleSucc i) j₀).2
  exact hnext_sub (seq i.val) hmem_next

/-! ### Upper bound and multiple-length monotonicity for zycles -/

/-- For every `k ≥ 3` and `d ∈ (0, 1]`, there exists a zycle length `l ≥ 2` such that
`singleCodegreeTuranDensity (zycle k l) ≤ d`. -/
theorem lem_zyclesupper {k : ℕ} (hk : 3 ≤ k) {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) :
    ∃ l : ℕ, 2 ≤ l ∧ singleCodegreeTuranDensity (zycle k l) ≤ d := by
  classical
  obtain ⟨m₀, hm₀_k, hm₀_prop⟩ :=
    exists_powersetCard_induce_codegree_ge (by omega : 2 ≤ k) (d / 2) (by positivity : 0 < d / 4)
  let M : ℕ := max m₀ ⌈((k - 1 : ℕ) : ℝ) / (d / 4)⌉₊
  have hm₀_M : m₀ ≤ M := le_max_left _ _
  have hceil_M : ⌈((k - 1 : ℕ) : ℝ) / (d / 4)⌉₊ ≤ M := le_max_right _ _
  have hlin_M : ((k - 1 : ℕ) : ℝ) ≤ (d / 2 - d / 4) * (M : ℝ) := by
    have h1 : ((k - 1 : ℕ) : ℝ) / (d / 4) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil_M)
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have h2k_M : 2 * k ≤ M := by
    have hk2 : ((2 * k : ℕ) : ℝ) * (d / 4) ≤ ((k - 1 : ℕ) : ℝ) := by
      have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
      have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hmul : ((2 * k : ℕ) : ℝ) * (d / 4) ≤ ((2 * k : ℕ) : ℝ) * (1 / 4) := by gcongr
      push_cast at hmul ⊢
      linarith
    have hdiv : ((2 * k : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / (d / 4) :=
      (le_div_iff₀ (by positivity)).mpr hk2
    have hM_real : ((2 * k : ℕ) : ℝ) ≤ (M : ℝ) :=
      hdiv.trans ((Nat.le_ceil _).trans (by exact_mod_cast hceil_M))
    exact_mod_cast hM_real
  have hk_M : k ≤ M := by omega
  obtain ⟨N₀, _, hN₀⟩ := hm₀_prop hm₀_M
  let mkH : Finset (Finset (Fin M)) → UniformHypergraph k (Fin M) := fun E ↦
    ⟨E.filter fun e ↦ #e = k, fun _ he ↦ (mem_filter.mp he).2⟩
  have hmkH : ∀ K : UniformHypergraph k (Fin M), mkH K.edges = K := fun K ↦ by
    ext e
    simp only [mkH, mem_filter]
    exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, K.edge_card e he⟩⟩
  let allK : Finset (UniformHypergraph k (Fin M)) :=
    (((univ : Finset (Fin M)).powersetCard k).powerset).image mkH
  have hmem_allK : ∀ K : UniformHypergraph k (Fin M), K ∈ allK := fun K ↦
    mem_image.mpr ⟨K.edges, mem_powerset.mpr K.edges_subset_powersetCard, hmkH K⟩
  let ℱ : Finset (Σ m : ℕ, UniformHypergraph k (Fin m)) :=
    (allK.filter fun K ↦ k - 1 ≤ minCodegree K).image fun K ↦ ⟨M, K⟩
  have hmem_ℱ : ∀ K : UniformHypergraph k (Fin M),
      k - 1 ≤ minCodegree K → (⟨M, K⟩ : Σ m : ℕ, UniformHypergraph k (Fin m)) ∈ ℱ :=
    fun K hK ↦ mem_image.mpr ⟨K, mem_filter.mpr ⟨hmem_allK K, hK⟩, rfl⟩
  have hℱ_ne : ℱ.Nonempty := by
    refine ⟨⟨M, complete k (Fin M)⟩, hmem_ℱ (complete k (Fin M)) ?_⟩
    rw [minCodegree_complete (by omega) (by rw [Fintype.card_fin]; omega), Fintype.card_fin]
    omega
  have hℱ_dens : codegreeTuranDensity k (ℱ : Set _) ≤ d / 2 := by
    refine codegreeTuranDensity_le_of_eventually_lt (by omega) (by positivity) ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn H hHfree
    by_contra! hmin
    have hcodeg : ∀ S : Finset (Fin n), #S = k - 1 →
        (d / 2) * (Fintype.card (Fin n) : ℝ) ≤ (H.codegree S : ℝ) := fun S hS ↦ by
      rw [Fintype.card_fin]
      exact hmin.trans (by exact_mod_cast minCodegree_le_codegree (H := H) hS)
    obtain ⟨U, hUm, hUcodeg⟩ := hN₀ H (by simpa using hn) hcodeg
    have hUcard : #U = M := (mem_powersetCard.mp hUm).2
    let R := restrictToFinset H U
    have hR_min : k - 1 ≤ minCodegree R := by
      refine (le_minCodegree_iff (by rw [Fintype.card_coe, hUcard]; omega)).mpr fun S hS ↦ ?_
      rw [codegree_restrictToFinset_eq S]
      have hSsub : S.image Subtype.val ⊆ U := fun x hx ↦ by
        rcases mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
      have hScard : #(S.image Subtype.val) = k - 1 := by
        rwa [card_image_of_injective S Subtype.val_injective]
      have hR_real : ((k - 1 : ℕ) : ℝ) ≤ ((H.induce U).codegree (S.image Subtype.val) : ℝ) :=
        hlin_M.trans (hUcodeg (S.image Subtype.val) hSsub hScard)
      exact_mod_cast hR_real
    let eU : ↥U ≃ Fin M := U.equivFinOfCardEq hUcard
    let K : UniformHypergraph k (Fin M) := R.mapEquiv eU
    have hK_min : k - 1 ≤ minCodegree K := by simpa [K] using hR_min
    have hK_emb : K.Embeds H :=
      embeds_trans (R.isoMapEquiv eU).symm.isInducedEmbed.isEmbed.embeds restrictToFinset_embeds
    exact (isFree_iff.mp hHfree) ⟨M, K⟩ (Finset.mem_coe.mpr (hmem_ℱ K hK_min)) hK_emb
  have hchoose2 : 2 ≤ M.choose (k - 1) := two_le_choose_sub_one hk h2k_M
  let L : ℕ := (Finset.Icc 2 (M.choose (k - 1))).lcm id
  have hL_ne : L ≠ 0 := by
    intro hL0
    rcases Finset.lcm_eq_zero_iff.mp hL0 with ⟨s, hs, hs0⟩
    simp only [mem_Icc, id_eq] at hs hs0
    omega
  let l : ℕ := k * L
  have hl_pos : 1 ≤ l := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hL_ne)
  have hl2 : 2 ≤ l := calc
    2 ≤ 3 * 1 := by omega
    _ ≤ k * L := Nat.mul_le_mul (by omega) (Nat.pos_of_ne_zero hL_ne)
  have hdvd_l : ∀ s : ℕ, 2 ≤ s → s ≤ M.choose (k - 1) → s ∣ l := fun s hs2 hs_le ↦
    dvd_mul_of_dvd_right (Finset.dvd_lcm (mem_Icc.mpr ⟨hs2, hs_le⟩)) k
  obtain ⟨_, N, _, hsup⟩ := prop_supersaturation (by omega : 2 ≤ k) (l * (k - 1)) ℱ hℱ_ne
    (by positivity : 0 < d / 2)
  refine ⟨l, hl2, singleCodegreeTuranDensity_le_of_eventually_embeds (by omega) hd0.le ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn H hmin
  have hmin' : (codegreeTuranDensity k (ℱ : Set _) + d / 2) * (n : ℝ) ≤ (minCodegree H : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hmin
  obtain ⟨F, hFmem, _, hblow⟩ := hsup hn H hmin'
  rcases mem_image.mp hFmem with ⟨K, hKfilt, hFeq⟩
  have hKmin : k - 1 ≤ minCodegree K := (mem_filter.mp hKfilt).2
  have hblowK : (blowup K (l * (k - 1))).Embeds H := by
    rcases F with ⟨m, F'⟩
    cases hFeq
    exact hblow
  obtain ⟨s, hs2, hs_le, φ, hφ⟩ := exists_zycle_isHom_of_minCodegree_ge (by omega) hk_M hKmin
  exact embeds_trans (zycle_embeds_blowup_of_dvd (by omega) hs2 hl_pos (hdvd_l s hs2 hs_le) hφ)
    hblowK

/-- For `2 ≤ k`, `2 ≤ l`, and `1 ≤ m`, increasing the zycle length by a factor of `m` does not
increase its codegree Turán density: `γ(Z_{m ⋅ l}^{(k)}) ≤ γ(Z_l^{(k)})`. -/
theorem singleCodegreeTuranDensity_zycle_mul_le {k l m : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hm : 1 ≤ m) :
    singleCodegreeTuranDensity (zycle k (m * l)) ≤ singleCodegreeTuranDensity (zycle k l) :=
  (singleCodegreeTuranDensity_mono_of_embeds (zycle_embeds_blowup_mul hk hl hm)).trans_eq
    (singleCodegreeTuranDensity_blowup_eq hk hm (zycle k l))

end Papers.arxiv_2502_13485
