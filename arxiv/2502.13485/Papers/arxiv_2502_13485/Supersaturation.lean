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

import Papers.arxiv_2502_13485.Sampling

/-!
# Codegree Supersaturation and Blow-Up Invariance of Codegree Turán Density

This module proves the codegree supersaturation theorem (originally due to Mubayi and Zhao) for
finite families of `k`-uniform hypergraphs over `TauCeti.UniformHypergraph`, together with its
blow-up and homomorphism monotonicity corollaries for `singleCodegreeTuranDensity`:

1. **Erdős (1964) ordered-tuple blow-up lemma**: `exists_pairwiseDisjoint_card_mem_tuple` extracts
   pairwise disjoint vertex classes of size `c` inside any sufficiently large host set supporting
   a dense `Finset` of injective `f`-tuples, so that every transversal tuple belongs to the
   family.
2. **Codegree supersaturation for finite families and single hypergraphs**: `prop_supersaturation`
   and `prop_supersaturation_single` show that exceeding `γ(ℱ) + ε` in minimum `(k - 1)`-codegree
   guarantees `ζ * n.choose |V(F)|` copies of some `F ∈ ℱ` and an embedding of the `c`-blow-up
   `blowup F c`.
3. **Blow-up invariance and homomorphism monotonicity**: `singleCodegreeTuranDensity_blowup_eq`
   (`γ(F(t)) = γ(F)` for `t ≥ 1`) and `singleCodegreeTuranDensity_le_of_isHom` (`γ(F) ≤ γ(G)`
   whenever `F` admits a homomorphism to `G`).

## Main declarations

- `Papers.arxiv_2502_13485.exists_pairwiseDisjoint_card_mem_tuple`
- `Papers.arxiv_2502_13485.prop_supersaturation`
- `Papers.arxiv_2502_13485.prop_supersaturation_single`
- `Papers.arxiv_2502_13485.singleCodegreeTuranDensity_blowup_eq`
- `Papers.arxiv_2502_13485.singleCodegreeTuranDensity_le_of_isHom`

## Source correspondence

All references below refer to `main.tex`
(`arXiv:2502.13485`, 2026-02-03), Section 2 (Preliminaries, lines 647–660):

- `\label{prop:supersaturation}` (lines 651–657): `prop_supersaturation` and
  `prop_supersaturation_single` (via `exists_pairwiseDisjoint_card_mem_tuple`).
- Homomorphism monotonicity of codegree Turán density (line 659):
  `singleCodegreeTuranDensity_blowup_eq` and `singleCodegreeTuranDensity_le_of_isHom`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_13485

open Finset Filter TauCeti TauCeti.UniformHypergraph

/-! ### Auxiliary combinatorial and embedding helpers -/

section Helpers

private lemma embeds_trans'' {k : ℕ} {U V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : UniformHypergraph k U} {G : UniformHypergraph k V} {H : UniformHypergraph k W}
    (h₁ : F.Embeds G) (h₂ : G.Embeds H) : F.Embeds H := by
  rcases embeds_iff.mp h₁ with ⟨_, hf⟩
  rcases embeds_iff.mp h₂ with ⟨_, hg⟩
  exact (hg.comp hf).embeds

private lemma embeds_of_isIso_left {k : ℕ} {U V W : Type*} [DecidableEq W]
    {F₁ : UniformHypergraph k U} {F₂ : UniformHypergraph k V} {H : UniformHypergraph k W}
    (hiso : F₁.IsIso F₂) (hemb : F₂.Embeds H) : F₁.Embeds H := by
  rcases isIso_iff.mp hiso with ⟨φ⟩
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  refine embeds_iff.mpr ⟨f ∘ φ, isEmbed_iff.mpr ⟨hfinj.comp (EquivLike.injective φ),
    isHom_iff.mpr fun e he ↦ ?_⟩⟩
  have himg : e.image (f ∘ φ) = (e.map φ.toEquiv.toEmbedding).image f := by
    ext w
    simp only [mem_image, Function.comp_apply, Finset.mem_map, Equiv.coe_toEmbedding,
      Iso.coe_toEquiv]
    exact ⟨fun ⟨u, hu, hw⟩ ↦ ⟨φ u, ⟨u, hu, rfl⟩, hw⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, hw⟩ ↦ ⟨u, hu, hw⟩⟩
  rw [himg]
  exact (isHom_iff.mp hfhom) _ (φ.map_mem_edges_iff.mpr he)

private lemma blowup_isIso_of_isIso {k c : ℕ} {U V : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {F₁ : UniformHypergraph k U} {F₂ : UniformHypergraph k V} (hiso : F₁.IsIso F₂) :
    (blowup F₁ c).IsIso (blowup F₂ c) := by
  rcases isIso_iff.mp hiso with ⟨φ⟩
  let ψ : U × Fin c ≃ V × Fin c := φ.toEquiv.prodCongr (Equiv.refl (Fin c))
  refine isIso_iff.mpr ⟨⟨ψ, fun e he ↦ ?_⟩⟩
  have he' : #(e.map ψ.toEmbedding) = k := by simpa using he
  rw [mem_edges_blowup_iff, mem_edges_blowup_iff]
  simp only [he, he', true_and]
  have himg : (e.map ψ.toEmbedding).image Prod.fst =
      (e.image Prod.fst).map φ.toEquiv.toEmbedding := by
    ext v
    simp only [mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨ψ p, ⟨p, hp, rfl⟩, rfl⟩
  rw [himg, φ.map_mem_edges_iff]

private lemma choose_le_two_pow (m d : ℕ) : m.choose d ≤ 2 ^ m := by
  by_cases hdm : d ≤ m
  · calc m.choose d = ∑ i ∈ ({d} : Finset ℕ), m.choose i := by simp
      _ ≤ ∑ i ∈ range (m + 1), m.choose i :=
          sum_le_sum_of_subset (singleton_subset_iff.mpr (mem_range.mpr (by omega)))
      _ = 2 ^ m := Nat.sum_range_choose m
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hdm)]
    exact Nat.zero_le _

private lemma choose_mul_factorial_le_pow (n c : ℕ) :
    (n.choose c : ℝ) * (c.factorial : ℝ) ≤ (n : ℝ) ^ c := by
  have hnat : n.choose c * c.factorial ≤ n ^ c := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n c
  exact_mod_cast hnat

private lemma descFactorial_ge_half_pow {m c : ℕ} (hmc : 2 * c ≤ m) :
    ((m : ℝ) / 2) ^ c ≤ (m.choose c : ℝ) * (c.factorial : ℝ) := by
  have hnat : m.choose c * c.factorial = ∏ i ∈ range c, (m - i) := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  have hcast : (m.choose c : ℝ) * (c.factorial : ℝ) =
      ∏ i ∈ range c, ((m : ℝ) - (i : ℝ)) := by
    have hR : ((m.choose c * c.factorial : ℕ) : ℝ) = ((∏ i ∈ range c, (m - i) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hR
    rw [hR]
    refine prod_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := by have := mem_range.mp hi; omega
    exact Nat.cast_sub him
  rw [hcast]
  calc ((m : ℝ) / 2) ^ c
      = ∏ _i ∈ range c, ((m : ℝ) / 2) := by rw [prod_const, card_range]
    _ ≤ ∏ i ∈ range c, ((m : ℝ) - (i : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
        have hi2 : 2 * i ≤ m := by have := mem_range.mp hi; omega
        have hiR : 2 * (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi2
        linarith

private lemma choose_ge_div_factorial_two_pow {n d : ℕ} (hdn : 2 * d ≤ n) :
    (1 / ((d.factorial : ℝ) * (2 : ℝ) ^ d)) * (n : ℝ) ^ d ≤ (n.choose d : ℝ) := by
  have hdesc := descFactorial_ge_half_pow hdn
  have hpow : ((n : ℝ) / 2) ^ d = (n : ℝ) ^ d / (2 : ℝ) ^ d := div_pow (n : ℝ) 2 d
  rw [hpow] at hdesc
  have hpos : (0 : ℝ) < (d.factorial : ℝ) * (2 : ℝ) ^ d := by positivity
  rw [one_div_mul_eq_div, div_le_iff₀ hpos]
  calc (n : ℝ) ^ d
      = ((n : ℝ) ^ d / (2 : ℝ) ^ d) * (2 : ℝ) ^ d := by field_simp
    _ ≤ ((n.choose d : ℝ) * (d.factorial : ℝ)) * (2 : ℝ) ^ d := by gcongr
    _ = (n.choose d : ℝ) * ((d.factorial : ℝ) * (2 : ℝ) ^ d) := by ring

private lemma card_powersetCard_superset_eq {n d m : ℕ} (hdm : d ≤ m)
    {W : Finset (Fin n)} (hW : #W = d) :
    #(((univ : Finset (Fin n)).powersetCard m).filter fun U ↦ W ⊆ U) =
      (n - d).choose (m - d) := by
  have hbij : #(((univ : Finset (Fin n)).powersetCard m).filter fun U ↦ W ⊆ U) =
      #((univ \ W).powersetCard (m - d)) := by
    refine card_bij (fun U _ ↦ U \ W) (fun U hU ↦ ?_) (fun U₁ hU₁ U₂ hU₂ hEq ↦ ?_)
      (fun S hS ↦ ?_)
    · rcases mem_filter.mp hU with ⟨hUm, hWU⟩
      rw [mem_powersetCard] at hUm ⊢
      exact ⟨subset_sdiff.mpr ⟨subset_univ _, disjoint_sdiff_self_left⟩,
        by rw [card_sdiff_of_subset hWU, hUm.2, hW]⟩
    · rw [← sdiff_union_of_subset (mem_filter.mp hU₁).2,
        ← sdiff_union_of_subset (mem_filter.mp hU₂).2, hEq]
    · rcases mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
      have hdisj : Disjoint S W := (subset_sdiff.mp hSsub).2
      refine ⟨S ∪ W, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
        subset_union_right⟩, union_sdiff_cancel_right hdisj⟩
      rw [card_union_of_disjoint hdisj, hScard, hW]
      omega
  rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ W), card_univ,
    Fintype.card_fin, hW]

end Helpers

/-! ### Erdős (1964) ordered-tuple blow-up lemma -/

/-- **Erdős (1964) ordered-tuple blow-up lemma**: for any tuple length `f : ℕ`, density
`0 < α ≤ 1`, and class size `1 ≤ c`, there exists `N : ℕ` such that every `T : Finset (Fin f → V)`
of injective tuples with `|T| ≥ α * |V|^f` (`|V| ≥ N`) contains a complete `f`-partite
blow-up `A 0 × ⋯ × A (f - 1)` with pairwise disjoint classes `A i` of cardinality `c`. -/
theorem exists_pairwiseDisjoint_card_mem_tuple (f : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {c : ℕ} (hc : 1 ≤ c) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], N ≤ Fintype.card V →
      ∀ T : Finset (Fin f → V), (∀ g ∈ T, Function.Injective g) →
        α * (Fintype.card V : ℝ) ^ f ≤ (#T : ℝ) →
        ∃ A : Fin f → Finset V, (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧
          (∀ i, #(A i) = c) ∧ (∀ g : Fin f → V, (∀ i, g i ∈ A i) → g ∈ T) := by
  induction f generalizing α with
  | zero =>
    refine ⟨1, fun {V} _ _ _ T _ hTcard ↦ ?_⟩
    have hT1 : α ≤ (#T : ℝ) := by simpa only [pow_zero, mul_one] using hTcard
    have hpos : (0 : ℝ) < (#T : ℝ) := hα0.trans_le hT1
    obtain ⟨g₀, hg₀⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun g _ ↦ ?_⟩
    rwa [Subsingleton.elim g g₀]
  | succ f ih =>
    classical
    let α' : ℝ := (α / 2) * (α / 4) ^ c
    have hα'0 : 0 < α' := mul_pos (half_pos hα0) (pow_pos (by positivity) c)
    have hα'1 : α' ≤ 1 := by
      have h1 : α / 2 ≤ 1 := by linarith
      have h2 : (α / 4) ^ c ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
      calc α' = (α / 2) * (α / 4) ^ c := rfl
        _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 1 := one_mul 1
    obtain ⟨N', hN'⟩ := ih hα'0 hα'1
    refine ⟨max (N' + c) ⌈4 * (c : ℝ) / α⌉₊, fun {V} _ _ hNV T hTinj hTcard ↦ ?_⟩
    let n : ℕ := Fintype.card V
    have hNc : N' + c ≤ n := (le_max_left _ _).trans hNV
    have hcn : c ≤ n := by omega
    have hN'n : N' ≤ n - c := by omega
    have hceil : 4 * (c : ℝ) / α ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hNV)
    have h2c : 2 * (c : ℝ) ≤ (α / 2) * (n : ℝ) := by
      rw [div_le_iff₀ hα0] at hceil
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let ext : (Fin f → V) → Finset V := fun h ↦ univ.filter fun v ↦ Fin.cons v h ∈ T
    let Good : Finset (Fin f → V) := univ.filter fun h ↦ (α / 2) * (n : ℝ) ≤ (#(ext h) : ℝ)
    have hT_eq : #T = ∑ h : Fin f → V, #(ext h) := by
      have hbij : #T = #((univ : Finset (Fin f → V)).sigma ext) := by
        refine card_bij (fun g _ ↦ ⟨fun i ↦ g i.succ, g 0⟩) (fun g hg ↦ ?_)
          (fun g₁ _ g₂ _ hEq ↦ ?_) (fun p hp ↦ ?_)
        · have hcons : Fin.cons (g 0) (fun i ↦ g i.succ) = g := by
            ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
          exact mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by rwa [hcons]⟩⟩
        · have h1 := (Sigma.mk.inj_iff.mp hEq).1
          have h2 := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
          ext i
          refine Fin.cases h2 (fun j ↦ congr_fun h1 j) i
        · rcases mem_sigma.mp hp with ⟨_, hv⟩
          exact ⟨Fin.cons p.2 p.1, (mem_filter.mp hv).2,
            Sigma.ext (by ext i; rfl) (heq_of_eq rfl)⟩
      rw [hbij, card_sigma]
    have hT_ub : (#T : ℝ) ≤ (#Good : ℝ) * (n : ℝ) + (α / 2) * (n : ℝ) ^ (f + 1) := by
      have hsplit : ∑ h : Fin f → V, (#(ext h) : ℝ) =
          ∑ h ∈ Good, (#(ext h) : ℝ) + ∑ h ∈ univ \ Good, (#(ext h) : ℝ) := by
        rw [add_comm, sum_sdiff (subset_univ Good)]
      have hgood_ub : ∑ h ∈ Good, (#(ext h) : ℝ) ≤ (#Good : ℝ) * (n : ℝ) := by
        calc ∑ h ∈ Good, (#(ext h) : ℝ)
            ≤ ∑ _h ∈ Good, (n : ℝ) := sum_le_sum fun h _ ↦ by
              exact_mod_cast (card_le_univ (ext h)).trans_eq rfl
          _ = (#Good : ℝ) * (n : ℝ) := by rw [sum_const, nsmul_eq_mul]
      have hbad_ub : ∑ h ∈ univ \ Good, (#(ext h) : ℝ) ≤ (α / 2) * (n : ℝ) ^ (f + 1) := by
        have hterm : ∀ h ∈ univ \ Good, (#(ext h) : ℝ) ≤ (α / 2) * (n : ℝ) := fun h hh ↦ by
          have hnot : ¬ (α / 2) * (n : ℝ) ≤ (#(ext h) : ℝ) := fun hle ↦
            (mem_sdiff.mp hh).2 (mem_filter.mpr ⟨mem_univ h, hle⟩)
          exact (not_le.mp hnot).le
        have hcard_le : (#(univ \ Good) : ℝ) ≤ (n : ℝ) ^ f := by
          have hnat : #(univ \ Good) ≤ n ^ f :=
            (card_le_card (subset_univ _)).trans_eq (by simp [n])
          exact_mod_cast hnat
        calc ∑ h ∈ univ \ Good, (#(ext h) : ℝ)
            ≤ ∑ _h ∈ univ \ Good, (α / 2) * (n : ℝ) := sum_le_sum hterm
          _ = (#(univ \ Good) : ℝ) * ((α / 2) * (n : ℝ)) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) ^ f * ((α / 2) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = (α / 2) * (n : ℝ) ^ (f + 1) := by rw [pow_succ]; ring
      have hTcast : (#T : ℝ) = ∑ h : Fin f → V, (#(ext h) : ℝ) := by exact_mod_cast hT_eq
      rw [hTcast, hsplit]
      exact add_le_add hgood_ub hbad_ub
    have hGood_lb : (α / 2) * (n : ℝ) ^ f ≤ (#Good : ℝ) := by
      have hTcard' : α * (n : ℝ) ^ (f + 1) ≤ (#T : ℝ) := hTcard
      have hmul : ((α / 2) * (n : ℝ) ^ f) * (n : ℝ) ≤ (#Good : ℝ) * (n : ℝ) := by
        have hpow : (n : ℝ) ^ (f + 1) = (n : ℝ) ^ f * (n : ℝ) := pow_succ (n : ℝ) f
        rw [hpow] at hTcard' hT_ub
        linarith
      exact le_of_mul_le_mul_right hmul hn_pos
    have hpowerset_lb : ∀ h ∈ Good,
        ((α / 4) ^ c / (c.factorial : ℝ)) * (n : ℝ) ^ c ≤
          (#((ext h).powersetCard c) : ℝ) := fun h hh ↦ by
      have hhm : (α / 2) * (n : ℝ) ≤ (#(ext h) : ℝ) := (mem_filter.mp hh).2
      have hmc : 2 * c ≤ #(ext h) := by exact_mod_cast h2c.trans hhm
      have hdesc := descFactorial_ge_half_pow hmc
      have hquarter : (α / 4) * (n : ℝ) ≤ (#(ext h) : ℝ) / 2 := by linarith
      have hpow_le : ((α / 4) * (n : ℝ)) ^ c ≤ ((#(ext h) : ℝ) / 2) ^ c :=
        pow_le_pow_left₀ (by positivity) hquarter c
      have hfac_pos : (0 : ℝ) < (c.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos c)
      rw [card_powersetCard]
      calc ((α / 4) ^ c / (c.factorial : ℝ)) * (n : ℝ) ^ c
          = ((α / 4) * (n : ℝ)) ^ c / (c.factorial : ℝ) := by rw [mul_pow]; ring
        _ ≤ (((#(ext h)).choose c : ℝ) * (c.factorial : ℝ)) / (c.factorial : ℝ) :=
            div_le_div_of_nonneg_right (hpow_le.trans hdesc) hfac_pos.le
        _ = ((#(ext h)).choose c : ℝ) := by field_simp
    have hswap : ∑ h ∈ Good, #((ext h).powersetCard c) =
        ∑ C ∈ (univ : Finset V).powersetCard c, #(Good.filter fun h ↦ C ⊆ ext h) := by
      have h1 : ∀ h ∈ Good, #((ext h).powersetCard c) =
          ∑ C ∈ (univ : Finset V).powersetCard c, if C ⊆ ext h then 1 else 0 := fun h _ ↦ by
        rw [← sum_filter, ← card_eq_sum_ones]
        congr 1
        ext C
        simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
        exact and_comm
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun C _ ↦ ?_
      rw [← sum_filter, ← card_eq_sum_ones]
    have hsum_lb : (n.choose c : ℝ) * (α' * (n : ℝ) ^ f) ≤
        ∑ C ∈ (univ : Finset V).powersetCard c, (#(Good.filter fun h ↦ C ⊆ ext h) : ℝ) := by
      have hswapR : (∑ C ∈ (univ : Finset V).powersetCard c,
            (#(Good.filter fun h ↦ C ⊆ ext h) : ℝ)) =
          ∑ h ∈ Good, (#((ext h).powersetCard c) : ℝ) := by
        exact_mod_cast hswap.symm
      rw [hswapR]
      calc (n.choose c : ℝ) * (α' * (n : ℝ) ^ f)
          ≤ ((n : ℝ) ^ c / (c.factorial : ℝ)) * (α' * (n : ℝ) ^ f) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos c))]
            exact choose_mul_factorial_le_pow n c
        _ = ((α / 2) * (n : ℝ) ^ f) * (((α / 4) ^ c / (c.factorial : ℝ)) * (n : ℝ) ^ c) := by
            dsimp only [α']; ring
        _ ≤ (#Good : ℝ) * (((α / 4) ^ c / (c.factorial : ℝ)) * (n : ℝ) ^ c) :=
            mul_le_mul_of_nonneg_right hGood_lb (by positivity)
        _ = ∑ _h ∈ Good, ((α / 4) ^ c / (c.factorial : ℝ)) * (n : ℝ) ^ c := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ h ∈ Good, (#((ext h).powersetCard c) : ℝ) := sum_le_sum hpowerset_lb
    have hexC : ∃ C ∈ (univ : Finset V).powersetCard c,
        α' * (n : ℝ) ^ f ≤ (#(Good.filter fun h ↦ C ⊆ ext h) : ℝ) := by
      by_contra! hall
      have hlt : ∑ C ∈ (univ : Finset V).powersetCard c,
            (#(Good.filter fun h ↦ C ⊆ ext h) : ℝ) <
          (n.choose c : ℝ) * (α' * (n : ℝ) ^ f) := by
        have hne : ((univ : Finset V).powersetCard c).Nonempty := by
          rw [powersetCard_nonempty, card_univ]
          exact hcn
        calc ∑ C ∈ (univ : Finset V).powersetCard c,
              (#(Good.filter fun h ↦ C ⊆ ext h) : ℝ)
            < ∑ _C ∈ (univ : Finset V).powersetCard c, α' * (n : ℝ) ^ f :=
              sum_lt_sum_of_nonempty hne hall
          _ = (n.choose c : ℝ) * (α' * (n : ℝ) ^ f) := by
              rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
      linarith
    rcases hexC with ⟨C, hCm, hC_lb⟩
    rcases mem_powersetCard.mp hCm with ⟨_, hCcard⟩
    obtain ⟨v₀, hv₀⟩ := card_pos.mp (by omega : 0 < #C)
    let V' : Type _ := ↥((univ : Finset V) \ C)
    have hV'card : Fintype.card V' = n - c := by
      rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ C), card_univ, hCcard]
    have hNV' : N' ≤ Fintype.card V' := hV'card ▸ hN'n
    let T' : Finset (Fin f → V') :=
      univ.filter fun h' ↦ Function.Injective h' ∧ ∀ v ∈ C, Fin.cons v (Subtype.val ∘ h') ∈ T
    have hT'inj : ∀ g ∈ T', Function.Injective g := fun g hg ↦ (mem_filter.mp hg).2.1
    have hGood_prop : ∀ h ∈ Good.filter fun h ↦ C ⊆ ext h,
        Function.Injective h ∧ (∀ i : Fin f, h i ∈ univ \ C) ∧
          (∀ v ∈ C, Fin.cons v h ∈ T) := by
      intro h hh
      have hCsub : C ⊆ ext h := (mem_filter.mp hh).2
      have hcons : ∀ v ∈ C, Fin.cons v h ∈ T := fun v hv ↦ (mem_filter.mp (hCsub hv)).2
      have hcons₀ : Function.Injective (Fin.cons v₀ h) := hTinj _ (hcons v₀ hv₀)
      have hinj : Function.Injective h := fun i j hij ↦
        Fin.succ_injective f (hcons₀ hij)
      have hdiff : ∀ i : Fin f, h i ∈ univ \ C := fun i ↦ by
        refine mem_sdiff.mpr ⟨mem_univ _, fun hiC ↦ ?_⟩
        have hinj_v := hTinj _ (hcons (h i) hiC)
        have h0i : (0 : Fin (f + 1)) = i.succ := hinj_v rfl
        exact Fin.succ_ne_zero i h0i.symm
      exact ⟨hinj, hdiff, hcons⟩
    have hGood_le_T' : #(Good.filter fun h ↦ C ⊆ ext h) ≤ #T' := by
      by_cases hne : Nonempty (Fin f → V')
      · let dflt : Fin f → V' := hne.some
        refine card_le_card_of_injOn
          (fun h ↦ if hm : ∀ i, h i ∈ univ \ C then fun i ↦ ⟨h i, hm i⟩ else dflt)
          (fun h hh ↦ ?_) (fun h₁ hh₁ h₂ hh₂ hEq ↦ ?_)
        · obtain ⟨hinj, hdiff, hcons⟩ := hGood_prop h hh
          dsimp only
          split_ifs
          refine mem_filter.mpr ⟨mem_univ _, fun i j hij ↦ hinj (congrArg Subtype.val hij),
            fun v hv ↦ ?_⟩
          simpa [Function.comp_def] using hcons v hv
        · obtain ⟨_, hd₁, _⟩ := hGood_prop h₁ hh₁
          obtain ⟨_, hd₂, _⟩ := hGood_prop h₂ hh₂
          dsimp only at hEq
          split_ifs at hEq
          ext i
          exact congrArg Subtype.val (congr_fun hEq i)
      · rw [Finset.card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun h hh ↦ ?_)]
        · exact Nat.zero_le _
        · obtain ⟨_, hdiff, _⟩ := hGood_prop h hh
          exact hne ⟨fun i ↦ ⟨h i, hdiff i⟩⟩
    have hT'card : α' * (Fintype.card V' : ℝ) ^ f ≤ (#T' : ℝ) := by
      have hpow_le : (Fintype.card V' : ℝ) ^ f ≤ (n : ℝ) ^ f := by
        refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ f
        exact_mod_cast (hV'card ▸ Nat.sub_le n c)
      calc α' * (Fintype.card V' : ℝ) ^ f
          ≤ α' * (n : ℝ) ^ f := mul_le_mul_of_nonneg_left hpow_le hα'0.le
        _ ≤ (#(Good.filter fun h ↦ C ⊆ ext h) : ℝ) := hC_lb
        _ ≤ (#T' : ℝ) := by exact_mod_cast hGood_le_T'
    obtain ⟨A', hA'disj, hA'card, hA'mem⟩ := hN' hNV' T' hT'inj hT'card
    let A : Fin (f + 1) → Finset V := Fin.cons C (fun i ↦ (A' i).image Subtype.val)
    refine ⟨A, ?_, ?_, ?_⟩
    · intro i j hij
      refine Fin.cases (fun j hij ↦ ?_) (fun i' j hij ↦ ?_) i j hij
      · refine Fin.cases (fun h0 ↦ absurd rfl h0) (fun j' _ ↦ ?_) j hij
        refine disjoint_left.mpr fun v hvC hvA ↦ ?_
        rcases mem_image.mp hvA with ⟨x, _, rfl⟩
        exact (mem_sdiff.mp x.2).2 hvC
      · refine Fin.cases (fun _ ↦ ?_) (fun j' hij' ↦ ?_) j hij
        · refine disjoint_right.mpr fun v hvC hvA ↦ ?_
          rcases mem_image.mp hvA with ⟨x, _, rfl⟩
          exact (mem_sdiff.mp x.2).2 hvC
        · have hij'' : i' ≠ j' := fun hEq ↦ hij' (congrArg Fin.succ hEq)
          refine disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
          rcases mem_image.mp hv₁ with ⟨x₁, hx₁, rfl⟩
          rcases mem_image.mp hv₂ with ⟨x₂, hx₂, hEq⟩
          have hx_eq : x₂ = x₁ := Subtype.ext hEq
          rw [hx_eq] at hx₂
          exact disjoint_left.mp (hA'disj hij'') hx₁ hx₂
    · intro i
      refine Fin.cases hCcard (fun i' ↦ ?_) i
      dsimp only [A]
      rw [Fin.cons_succ, card_image_of_injective _ Subtype.val_injective, hA'card i']
    · intro g hg
      have hg0 : g 0 ∈ C := hg 0
      have hg_succ : ∀ i : Fin f, g i.succ ∈ (A' i).image Subtype.val := fun i ↦ by
        simpa only [A, Fin.cons_succ] using hg i.succ
      have hg_sub : ∀ i : Fin f, g i.succ ∈ univ \ C := fun i ↦ by
        rcases mem_image.mp (hg_succ i) with ⟨x, _, hx⟩
        exact hx ▸ x.2
      let g' : Fin f → V' := fun i ↦ ⟨g i.succ, hg_sub i⟩
      have hg'mem : ∀ i : Fin f, g' i ∈ A' i := fun i ↦ by
        rcases mem_image.mp (hg_succ i) with ⟨x, hxA, hxval⟩
        have hxEq : x = g' i := Subtype.ext hxval
        rwa [← hxEq]
      have hg'T : g' ∈ T' := hA'mem g' hg'mem
      have hcons : Fin.cons (g 0) (Subtype.val ∘ g') ∈ T :=
        (mem_filter.mp hg'T).2.2 (g 0) hg0
      have hEq : Fin.cons (g 0) (Subtype.val ∘ g') = g := by
        ext i
        refine Fin.cases rfl (fun _ ↦ rfl) i
      rwa [← hEq]

/-! ### Codegree supersaturation -/

/-- **Codegree supersaturation**: for any `k ≥ 2`, `c : ℕ`, nonempty finite forbidden family `ℱ`
of `k`-uniform hypergraphs, and `ε > 0`, there exist `ζ > 0` and `N : ℕ` such that every `n`-vertex
`k`-uniform hypergraph `H` (`n ≥ N`) with `minCodegree H ≥ (codegreeTuranDensity k ℱ + ε) * n`
contains at least `ζ * n.choose F.1` copies of some `F ∈ ℱ`, and consequently contains an
embedding of `blowup F c`. -/
theorem prop_supersaturation {k : ℕ} (hk : 2 ≤ k) (c : ℕ)
    (ℱ : Finset (Σ d : ℕ, UniformHypergraph k (Fin d))) (hℱ : ℱ.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ζ : ℝ) (N : ℕ), 0 < ζ ∧ ∀ {n : ℕ}, N ≤ n → ∀ H : UniformHypergraph k (Fin n),
      (codegreeTuranDensity k (ℱ : Set _) + ε) * (n : ℝ) ≤ (minCodegree H : ℝ) →
      ∃ F ∈ ℱ,
        ζ * (n.choose F.1 : ℝ) ≤
          (#(@Finset.filter (Finset (Fin n)) (fun U ↦ F.2.Embeds (restrictToFinset H U))
            (Classical.decPred _) ((univ : Finset (Fin n)).powersetCard F.1)) : ℝ) ∧
        (blowup F.2 c).Embeds H := by
  classical
  let γ : ℝ := codegreeTuranDensity k (ℱ : Set _)
  obtain ⟨m₀, hm₀, hm₀_prop⟩ := card_powersetCard_induce_codegree_ge hk (γ + ε) (half_pos hε)
  have htend := tendsto_codegreeTuranNumber_div_codegreeTuranDensity hk (ℱ : Set _)
  have hev : ∀ᶠ m in atTop,
      (codegreeTuranNumber k (ℱ : Set _) m : ℝ) / (m : ℝ) < γ + ε / 2 :=
    htend.eventually (gt_mem_nhds (by dsimp only [γ]; linarith))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hev
  let dMax : ℕ := ℱ.sup Sigma.fst
  let m : ℕ := max (max m₀ M₁) (max 1 dMax)
  have hm_m₀ : m₀ ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have hm_M₁ : M₁ ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have hm1 : 1 ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hm_dMax : dMax ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hkm : k ≤ m := hm₀.trans hm_m₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_ex : (codegreeTuranNumber k (ℱ : Set _) m : ℝ) < (γ + ε / 2) * (m : ℝ) :=
    (div_lt_iff₀ hm_pos).mp (hM₁ m hm_M₁)
  obtain ⟨N₀, hmN₀, hN₀⟩ := hm₀_prop hm_m₀
  let ζ : ℝ := 1 / (2 * (#ℱ : ℝ) * (2 : ℝ) ^ m)
  have hℱ_pos : (0 : ℝ) < (#ℱ : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hℱ)
  have hζ : 0 < ζ := by positivity
  let α_min : ℝ := 1 / (2 * (#ℱ : ℝ) * (2 : ℝ) ^ m * (m.factorial : ℝ) * (2 : ℝ) ^ m)
  have hα_pos : 0 < α_min := by positivity
  have hα_le : α_min ≤ 1 := by
    have hdenom_nat : 1 ≤ 2 * #ℱ * 2 ^ m * m.factorial * 2 ^ m :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (card_pos.mpr hℱ))
        (pow_pos (by omega) m)) (Nat.factorial_pos m)) (pow_pos (by omega) m)
    have hdenom : (1 : ℝ) ≤ 2 * (#ℱ : ℝ) * (2 : ℝ) ^ m * (m.factorial : ℝ) * (2 : ℝ) ^ m := by
      exact_mod_cast hdenom_nat
    exact div_le_one_of_le₀ hdenom (by positivity)
  let N_of : ℕ → ℕ := fun d ↦
    (exists_pairwiseDisjoint_card_mem_tuple d hα_pos hα_le (Nat.le_max_right c 1)).choose
  have hN_of : ∀ d : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N_of d ≤ Fintype.card V →
      ∀ T : Finset (Fin d → V), (∀ g ∈ T, Function.Injective g) →
        α_min * (Fintype.card V : ℝ) ^ d ≤ (#T : ℝ) →
        ∃ A : Fin d → Finset V, (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧
          (∀ i, #(A i) = max c 1) ∧ (∀ g : Fin d → V, (∀ i, g i ∈ A i) → g ∈ T) := fun d ↦
    (exists_pairwiseDisjoint_card_mem_tuple d hα_pos hα_le (Nat.le_max_right c 1)).choose_spec
  let N_tuple : ℕ := (range (dMax + 1)).sup N_of
  let N : ℕ := max N₀ (max (2 * m) N_tuple)
  refine ⟨ζ, N, hζ, fun {n} hn H hmin ↦ ?_⟩
  have hn_N₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn_2m : 2 * m ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_tuple : N_tuple ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hmn : m ≤ n := hmN₀.trans hn_N₀
  have hcodeg : ∀ S : Finset (Fin n), #S = k - 1 →
      (γ + ε) * (Fintype.card (Fin n) : ℝ) ≤ (H.codegree S : ℝ) := by
    intro S hS
    rw [Fintype.card_fin]
    exact hmin.trans (by exact_mod_cast minCodegree_le_codegree (H := H) hS)
  have hsample := hN₀ H (by simpa using hn_N₀) hcodeg
  let GoodU_all := ((univ : Finset (Fin n)).powersetCard m).filter fun U ↦
    ∀ T ⊆ U, #T = k - 1 → ((γ + ε) - ε / 2) * (m : ℝ) ≤ ((H.induce U).codegree T : ℝ)
  have hGoodU_embed : ∀ U ∈ GoodU_all, ∃ F ∈ ℱ, F.2.Embeds (restrictToFinset H U) := by
    intro U hU
    rcases mem_filter.mp hU with ⟨hUm, hUcodeg⟩
    have hUcard : Fintype.card ↥U = m := by rw [Fintype.card_coe, (mem_powersetCard.mp hUm).2]
    let R := restrictToFinset H U
    have hkR : k - 1 ≤ Fintype.card ↥U := by rw [hUcard]; omega
    obtain ⟨S, hScard, hSeq⟩ := exists_codegree_eq_minCodegree (H := R) hkR
    have hSimg_sub : S.image Subtype.val ⊆ U := fun x hx ↦ by
      rcases mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
    have hSimg_card : #(S.image Subtype.val) = k - 1 := by
      rwa [card_image_of_injective S Subtype.val_injective]
    have hRmin : (γ + ε / 2) * (m : ℝ) ≤ (minCodegree R : ℝ) := by
      rw [← hSeq, codegree_restrictToFinset_eq S]
      have h1 := hUcodeg (S.image Subtype.val) hSimg_sub hSimg_card
      linarith
    by_contra! hfree
    have hRfree : R.IsFree (ℱ : Set _) :=
      isFree_iff.mpr fun F hF ↦ hfree F hF
    have hRle : minCodegree R ≤ codegreeTuranNumber k (ℱ : Set _) m :=
      (minCodegree_le_codegreeTuranNumber_of_fintype hRfree).trans_eq
        (congrArg (codegreeTuranNumber k (ℱ : Set _)) hUcard)
    have hRleR : (minCodegree R : ℝ) ≤ (codegreeTuranNumber k (ℱ : Set _) m : ℝ) := by
      exact_mod_cast hRle
    linarith
  have hGoodU_sum : (#GoodU_all : ℝ) ≤ ∑ F ∈ ℱ,
      (#(((univ : Finset (Fin n)).powersetCard m).filter fun U ↦
        F.2.Embeds (restrictToFinset H U)) : ℝ) := by
    have hsub : GoodU_all ⊆ ℱ.biUnion fun F ↦
        ((univ : Finset (Fin n)).powersetCard m).filter fun U ↦
          F.2.Embeds (restrictToFinset H U) := fun U hU ↦ by
      obtain ⟨F, hF, hFemb⟩ := hGoodU_embed U hU
      exact mem_biUnion.mpr ⟨F, hF, mem_filter.mpr ⟨(mem_filter.mp hU).1, hFemb⟩⟩
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hchoose_sum : (1 / 2 : ℝ) * (n.choose m : ℝ) ≤ ∑ F ∈ ℱ,
      (#(((univ : Finset (Fin n)).powersetCard m).filter fun U ↦
        F.2.Embeds (restrictToFinset H U)) : ℝ) := by
    have hsample' : (1 / 2 : ℝ) * (n.choose m : ℝ) ≤ (#GoodU_all : ℝ) := by
      simpa only [Fintype.card_fin] using hsample
    exact hsample'.trans hGoodU_sum
  have hexF : ∃ F ∈ ℱ, (1 / (2 * (#ℱ : ℝ))) * (n.choose m : ℝ) ≤
      (#(((univ : Finset (Fin n)).powersetCard m).filter fun U ↦
        F.2.Embeds (restrictToFinset H U)) : ℝ) := by
    by_contra! hall
    have hlt : ∑ F ∈ ℱ, (#(((univ : Finset (Fin n)).powersetCard m).filter fun U ↦
          F.2.Embeds (restrictToFinset H U)) : ℝ) <
        (1 / 2 : ℝ) * (n.choose m : ℝ) := by
      calc ∑ F ∈ ℱ, (#(((univ : Finset (Fin n)).powersetCard m).filter fun U ↦
            F.2.Embeds (restrictToFinset H U)) : ℝ)
          < ∑ _F ∈ ℱ, (1 / (2 * (#ℱ : ℝ))) * (n.choose m : ℝ) :=
            sum_lt_sum_of_nonempty hℱ hall
        _ = (1 / 2 : ℝ) * (n.choose m : ℝ) := by
            rw [sum_const, nsmul_eq_mul]
            field_simp
    linarith
  rcases hexF with ⟨F, hFmem, hFU_lb⟩
  let d : ℕ := F.1
  have hd_dMax : d ≤ dMax := Finset.le_sup (f := Sigma.fst) hFmem
  have hdm : d ≤ m := hd_dMax.trans hm_dMax
  have h2dn : 2 * d ≤ n := (Nat.mul_le_mul_left 2 hdm).trans hn_2m
  let GoodU_F := ((univ : Finset (Fin n)).powersetCard m).filter fun U ↦
    F.2.Embeds (restrictToFinset H U)
  let GoodW_F := ((univ : Finset (Fin n)).powersetCard d).filter fun W ↦
    F.2.Embeds (restrictToFinset H W)
  have hU_cov : GoodU_F ⊆ GoodW_F.biUnion fun W ↦
      ((univ : Finset (Fin n)).powersetCard m).filter fun U ↦ W ⊆ U := by
    intro U hU
    rcases mem_filter.mp hU with ⟨hUm, hFemb⟩
    rcases embeds_iff.mp hFemb with ⟨g, hg⟩
    rcases isEmbed_iff.mp hg with ⟨hginj, hghom⟩
    let g_amb : Fin d → Fin n := fun i ↦ (g i).1
    have hg_amb_inj : Function.Injective g_amb := Subtype.val_injective.comp hginj
    let W : Finset (Fin n) := univ.image g_amb
    have hWcard : #W = d := by
      rw [card_image_of_injective _ hg_amb_inj, card_univ, Fintype.card_fin]
    have hWU : W ⊆ U := fun v hv ↦ by
      rcases mem_image.mp hv with ⟨i, _, rfl⟩
      exact (g i).2
    have hWemb : F.2.Embeds (restrictToFinset H W) := by
      let gW : Fin d → ↥W := fun i ↦ ⟨g_amb i, mem_image_of_mem g_amb (mem_univ i)⟩
      have hgWinj : Function.Injective gW := fun i j hij ↦
        hg_amb_inj (congrArg (fun x : ↥W ↦ x.1) hij)
      refine embeds_iff.mpr ⟨gW, isEmbed_iff.mpr ⟨hgWinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
      rw [mem_edges_restrictToFinset_iff]
      have himg : (e.image gW).image Subtype.val = (e.image g).image Subtype.val := by
        rw [image_image, image_image]
        rfl
      rw [himg, ← mem_edges_restrictToFinset_iff]
      exact (isHom_iff.mp hghom) e he
    exact mem_biUnion.mpr
      ⟨W, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ W, hWcard⟩, hWemb⟩,
        mem_filter.mpr ⟨hUm, hWU⟩⟩
  have hU_le_W : #GoodU_F ≤ #GoodW_F * (n - d).choose (m - d) := by
    calc #GoodU_F
        ≤ #(GoodW_F.biUnion fun W ↦
            ((univ : Finset (Fin n)).powersetCard m).filter fun U ↦ W ⊆ U) :=
          card_le_card hU_cov
      _ ≤ ∑ W ∈ GoodW_F, #(((univ : Finset (Fin n)).powersetCard m).filter fun U ↦ W ⊆ U) :=
          card_biUnion_le
      _ = ∑ _W ∈ GoodW_F, (n - d).choose (m - d) :=
          sum_congr rfl fun W hW ↦ card_powersetCard_superset_eq hdm
            (mem_powersetCard.mp (mem_filter.mp hW).1).2
      _ = #GoodW_F * (n - d).choose (m - d) := by rw [sum_const, smul_eq_mul]
  have hchoose_mul : (n.choose m : ℝ) * (m.choose d : ℝ) =
      (n.choose d : ℝ) * ((n - d).choose (m - d) : ℝ) := by
    exact_mod_cast Nat.choose_mul hdm
  have hsub_pos : (0 : ℝ) < ((n - d).choose (m - d) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hmd_pos : (0 : ℝ) < (m.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hdm)
  have hW_lb_md : (1 / (2 * (#ℱ : ℝ) * (m.choose d : ℝ))) * (n.choose d : ℝ) ≤
      (#GoodW_F : ℝ) := by
    have hmul : (1 / (2 * (#ℱ : ℝ) * (m.choose d : ℝ))) * (n.choose d : ℝ) *
        ((n - d).choose (m - d) : ℝ) * (m.choose d : ℝ) ≤
        (#GoodW_F : ℝ) * ((n - d).choose (m - d) : ℝ) * (m.choose d : ℝ) := by
      calc (1 / (2 * (#ℱ : ℝ) * (m.choose d : ℝ))) * (n.choose d : ℝ) *
            ((n - d).choose (m - d) : ℝ) * (m.choose d : ℝ)
          = (1 / (2 * (#ℱ : ℝ))) * ((n.choose d : ℝ) * ((n - d).choose (m - d) : ℝ)) := by
            field_simp
        _ = (1 / (2 * (#ℱ : ℝ))) * (n.choose m : ℝ) * (m.choose d : ℝ) := by
            rw [← hchoose_mul]; ring
        _ ≤ (#GoodU_F : ℝ) * (m.choose d : ℝ) :=
            mul_le_mul_of_nonneg_right hFU_lb hmd_pos.le
        _ ≤ (#GoodW_F : ℝ) * ((n - d).choose (m - d) : ℝ) * (m.choose d : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ hmd_pos.le
            exact_mod_cast hU_le_W
    have hpos_rhs : (0 : ℝ) < ((n - d).choose (m - d) : ℝ) * (m.choose d : ℝ) :=
      mul_pos hsub_pos hmd_pos
    exact le_of_mul_le_mul_right (by linarith) hpos_rhs
  have hW_lb : ζ * (n.choose d : ℝ) ≤ (#GoodW_F : ℝ) := by
    have hch_le : (m.choose d : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast choose_le_two_pow m d
    have hζ_le : ζ ≤ 1 / (2 * (#ℱ : ℝ) * (m.choose d : ℝ)) := by
      dsimp only [ζ]
      refine one_div_le_one_div_of_le (by positivity) ?_
      gcongr
    exact (mul_le_mul_of_nonneg_right hζ_le (Nat.cast_nonneg _)).trans hW_lb_md
  refine ⟨F, hFmem, hW_lb, ?_⟩
  by_cases hc0 : c = 0
  · subst hc0
    refine embeds_iff.mpr ⟨fun p ↦ Fin.elim0 p.2, isEmbed_iff.mpr
      ⟨fun p ↦ Fin.elim0 p.2, isHom_iff.mpr fun e he ↦ ?_⟩⟩
    have hecard : #e = k := (blowup F.2 0).edge_card e he
    have he0 : #e = 0 := by
      have hemp : e = ∅ := eq_empty_iff_forall_notMem.mpr fun p _ ↦ Fin.elim0 p.2
      simp [hemp]
    omega
  · have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
    have hcmax : max c 1 = c := max_eq_left hc1
    let T : Finset (Fin d → Fin n) := univ.filter fun g ↦ F.2.IsEmbed H g
    have hTinj : ∀ g ∈ T, Function.Injective g := fun g hg ↦
      (isEmbed_iff.mp (mem_filter.mp hg).2).1
    have hW_le_T : #GoodW_F ≤ #T := by
      have hcov : GoodW_F ⊆ T.image fun g ↦ (univ : Finset (Fin d)).image g := by
        intro W hW
        rcases mem_filter.mp hW with ⟨hWd, hFemb⟩
        have hWcard : #W = d := (mem_powersetCard.mp hWd).2
        rcases embeds_iff.mp hFemb with ⟨g, hg⟩
        rcases isEmbed_iff.mp hg with ⟨hginj, hghom⟩
        let g_amb : Fin d → Fin n := fun i ↦ (g i).1
        have hg_amb_inj : Function.Injective g_amb := Subtype.val_injective.comp hginj
        have hg_amb_hom : F.2.IsHom H g_amb := isHom_iff.mpr fun e he ↦ by
          have heR := (isHom_iff.mp hghom) e he
          rw [mem_edges_restrictToFinset_iff] at heR
          rwa [image_image] at heR
        have hg_amb_mem : g_amb ∈ T :=
          mem_filter.mpr ⟨mem_univ _, isEmbed_iff.mpr ⟨hg_amb_inj, hg_amb_hom⟩⟩
        have himgW : (univ : Finset (Fin d)).image g_amb = W := by
          refine eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_
          · rcases mem_image.mp hv with ⟨i, _, rfl⟩
            exact (g i).2
          · rw [card_image_of_injective _ hg_amb_inj, card_univ, Fintype.card_fin, hWcard]
        exact mem_image.mpr ⟨g_amb, hg_amb_mem, himgW⟩
      exact (card_le_card hcov).trans card_image_le
    have hT_lb : α_min * (Fintype.card (Fin n) : ℝ) ^ d ≤ (#T : ℝ) := by
      rw [Fintype.card_fin]
      have h1 : α_min ≤ ζ * (1 / ((d.factorial : ℝ) * (2 : ℝ) ^ d)) := by
        have hfac : (d.factorial : ℝ) ≤ (m.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le hdm
        have hpow2 : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ m := by
          gcongr
          norm_num
        have hmul : (d.factorial : ℝ) * (2 : ℝ) ^ d ≤ (m.factorial : ℝ) * (2 : ℝ) ^ m :=
          mul_le_mul hfac hpow2 (by positivity) (by positivity)
        have hle : 1 / ((m.factorial : ℝ) * (2 : ℝ) ^ m) ≤
            1 / ((d.factorial : ℝ) * (2 : ℝ) ^ d) :=
          one_div_le_one_div_of_le (by positivity) hmul
        calc α_min
            = ζ * (1 / ((m.factorial : ℝ) * (2 : ℝ) ^ m)) := by
              dsimp only [α_min, ζ]; ring
          _ ≤ ζ * (1 / ((d.factorial : ℝ) * (2 : ℝ) ^ d)) :=
              mul_le_mul_of_nonneg_left hle hζ.le
      calc α_min * (n : ℝ) ^ d
          ≤ ζ * (1 / ((d.factorial : ℝ) * (2 : ℝ) ^ d)) * (n : ℝ) ^ d :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ζ * ((1 / ((d.factorial : ℝ) * (2 : ℝ) ^ d)) * (n : ℝ) ^ d) := by ring
        _ ≤ ζ * (n.choose d : ℝ) :=
            mul_le_mul_of_nonneg_left (choose_ge_div_factorial_two_pow h2dn) hζ.le
        _ ≤ (#GoodW_F : ℝ) := hW_lb
        _ ≤ (#T : ℝ) := by exact_mod_cast hW_le_T
    have hN_d : N_of d ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      exact (Finset.le_sup (f := N_of) (mem_range.mpr (by omega))).trans hn_tuple
    obtain ⟨A, hAdisj, hAcard', hAmem⟩ := hN_of d hN_d T hTinj hT_lb
    have hAcard : ∀ i : Fin d, #(A i) = c := fun i ↦ (hAcard' i).trans hcmax
    let eA : ∀ i : Fin d, Fin c ≃ ↥(A i) := fun i ↦ ((A i).equivFinOfCardEq (hAcard i)).symm
    let ψ : Fin d × Fin c → Fin n := fun p ↦ (eA p.1 p.2).1
    have hψinj : Function.Injective ψ := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
      have hi : i₁ = i₂ := by
        by_contra hne
        have hmem : (eA i₁ j₁).1 ∈ A i₂ := by
          change ψ (i₁, j₁) ∈ A i₂
          rw [hEq]
          exact (eA i₂ j₂).2
        exact disjoint_left.mp (hAdisj hne) (eA i₁ j₁).2 hmem
      subst hi
      exact Prod.ext rfl ((eA i₁).injective (Subtype.ext hEq))
    refine embeds_iff.mpr ⟨ψ, isEmbed_iff.mpr ⟨hψinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
    rcases mem_edges_blowup_iff.mp he with ⟨hecard, heF⟩
    have heFcard : #(e.image Prod.fst) = k := F.2.edge_card _ heF
    have hinjOn := card_image_iff.mp (heFcard.trans hecard.symm)
    let g : Fin d → Fin n := fun i ↦
      if h : ∃ p ∈ e, p.1 = i then ψ h.choose
      else (eA i ⟨0, hc1⟩).1
    have hg_mem : ∀ i : Fin d, g i ∈ A i := fun i ↦ by
      dsimp only [g]
      split_ifs with h
      · simpa only [ψ, h.choose_spec.2] using (eA h.choose.1 h.choose.2).2
      · exact (eA i ⟨0, hc1⟩).2
    have hg_eq : ∀ p ∈ e, g p.1 = ψ p := fun p hp ↦ by
      dsimp only [g]
      split_ifs with h
      · rw [hinjOn h.choose_spec.1 hp h.choose_spec.2]
      · exact absurd ⟨p, hp, rfl⟩ h
    have hgT : g ∈ T := hAmem g hg_mem
    have hghom : F.2.IsHom H g := (isEmbed_iff.mp (mem_filter.mp hgT).2).2
    have himg : e.image ψ = (e.image Prod.fst).image g := by
      rw [image_image]
      exact image_congr fun p hp ↦ (hg_eq p hp).symm
    rw [himg]
    exact (isHom_iff.mp hghom) _ heF

/-- **Single-hypergraph codegree supersaturation**: specialization of codegree supersaturation to a
single `k`-uniform hypergraph `F` on a finite vertex type `V`. -/
theorem prop_supersaturation_single {k : ℕ} (hk : 2 ≤ k) (c : ℕ) {V : Type*} [Fintype V]
    [DecidableEq V] (F : UniformHypergraph k V) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ζ : ℝ) (N : ℕ), 0 < ζ ∧ ∀ {n : ℕ}, N ≤ n → ∀ H : UniformHypergraph k (Fin n),
      (singleCodegreeTuranDensity F + ε) * (n : ℝ) ≤ (minCodegree H : ℝ) →
      ζ * (n.choose (Fintype.card V) : ℝ) ≤
        (#(@Finset.filter (Finset (Fin n)) (fun U ↦ F.Embeds (restrictToFinset H U))
          (Classical.decPred _) ((univ : Finset (Fin n)).powersetCard (Fintype.card V))) : ℝ) ∧
      (blowup F c).Embeds H := by
  classical
  let d : ℕ := Fintype.card V
  let φ : V ≃ Fin d := Fintype.equivFin V
  let F' : UniformHypergraph k (Fin d) := F.mapEquiv φ
  have hiso : F.IsIso F' := isIso_iff.mpr ⟨F.isoMapEquiv φ⟩
  let ℱ : Finset (Σ m : ℕ, UniformHypergraph k (Fin m)) := {⟨d, F'⟩}
  have hdens : codegreeTuranDensity k (ℱ : Set _) = singleCodegreeTuranDensity F := by
    have hfree : ∀ n : ℕ, freeHypergraphs k (ℱ : Set _) n =
        freeHypergraphs k (singletonFamily F') n := fun n ↦ by
      ext H
      rw [mem_freeHypergraphs_iff, mem_freeHypergraphs_iff, isFree_singletonFamily_iff,
        isFree_iff]
      dsimp only [ℱ]
      rw [Finset.coe_singleton]
      simp only [Set.mem_singleton_iff, forall_eq]
    have hnum : ∀ n : ℕ, codegreeTuranNumber k (ℱ : Set _) n =
        codegreeTuranNumber k (singletonFamily F') n := fun n ↦ by
      rw [codegreeTuranNumber_def, codegreeTuranNumber_def, hfree n]
    have hdens' : codegreeTuranDensity k (ℱ : Set _) = singleCodegreeTuranDensity F' := by
      rw [singleCodegreeTuranDensity_def, codegreeTuranDensity_def, codegreeTuranDensity_def]
      congr 2
      funext n
      rw [hnum n]
    exact hdens'.trans (singleCodegreeTuranDensity_congr hiso.symm)
  obtain ⟨ζ, N, hζ, hprop⟩ := prop_supersaturation hk c ℱ (Finset.singleton_nonempty _) hε
  refine ⟨ζ, N, hζ, fun {n} hn H hmin ↦ ?_⟩
  rw [← hdens] at hmin
  obtain ⟨G, hG, hcnt, hblow⟩ := hprop hn H hmin
  rcases Finset.mem_singleton.mp hG with rfl
  refine ⟨?_, ?_⟩
  · refine hcnt.trans ?_
    exact_mod_cast card_le_card fun U hU ↦ by
      rcases mem_filter.mp hU with ⟨hUd, hF'emb⟩
      exact mem_filter.mpr ⟨hUd, embeds_of_isIso_left hiso hF'emb⟩
  · exact embeds_of_isIso_left (blowup_isIso_of_isIso hiso) hblow

/-! ### Blow-up invariance and homomorphism monotonicity -/

/-- **Blow-up invariance of codegree Turán density**: for `k ≥ 2`, `t ≥ 1`, and any finite
`k`-uniform hypergraph `F`, `γ(F(t)) = γ(F)`. -/
theorem singleCodegreeTuranDensity_blowup_eq {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    {V : Type*} [Fintype V] [DecidableEq V] (F : UniformHypergraph k V) :
    singleCodegreeTuranDensity (blowup F t) = singleCodegreeTuranDensity F := by
  refine le_antisymm ?_ (singleCodegreeTuranDensity_mono_of_embeds (embeds_blowup_self ht))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, N, _, hprop⟩ := prop_supersaturation_single hk t F hε
  have hnonneg : 0 ≤ singleCodegreeTuranDensity F + ε :=
    add_nonneg (singleCodegreeTuranDensity_nonneg F) hε.le
  refine singleCodegreeTuranDensity_le_of_eventually_embeds hk hnonneg ?_
  filter_upwards [eventually_ge_atTop N] with n hn H hmin
  exact (hprop hn H hmin).2

/-- **Homomorphism monotonicity of codegree Turán density**: if `k ≥ 2` and `φ : U → V` is a
hypergraph homomorphism from `F` to `G`, then `γ(F) ≤ γ(G)`. -/
theorem singleCodegreeTuranDensity_le_of_isHom {k : ℕ} (hk : 2 ≤ k) {U V : Type*}
    [Fintype U] [Fintype V] [DecidableEq V] {F : UniformHypergraph k U}
    {G : UniformHypergraph k V} {φ : U → V} (hφ : F.IsHom G φ) :
    singleCodegreeTuranDensity F ≤ singleCodegreeTuranDensity G := by
  let t : ℕ := max 1 (Fintype.card U)
  have hemb : F.Embeds (blowup G t) :=
    embeds_trans'' (embeds_blowup_of_isHom hφ) (blowup_embeds_mono (le_max_right 1 _))
  exact (singleCodegreeTuranDensity_mono_of_embeds hemb).trans_eq
    (singleCodegreeTuranDensity_blowup_eq hk (le_max_left 1 _) G)

end Papers.arxiv_2502_13485
