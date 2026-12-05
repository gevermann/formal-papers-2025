module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Housholder, Layna
   Mangiapanello, Steven Senger, "VC-dimension of subsets of Hamming graphs", arXiv:2505.14641,
   https://arxiv.org/abs/2505.14641v1, DOI: https://doi.org/10.1007/s00373-026-03046-4. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14641.Configurations

/-!
# Shifted Subcube Banner and Parity Hyperplane Constructions in Hamming Graphs

This module formalizes the higher-dimensional VC-dimension `1` constructions in Section 4.1 and
Section 4.2 of *VC-dimension of subsets of Hamming graphs* (`arXiv:2505.14641v1`) by Christopher
Housholder, Layna Mangiapanello, and Steven Senger:

1. **Star-centered induced VC-dimension bound**: `vcDim_induce_le_one_of_star` proves that if
   every edge in the induced subgraph of `G` on `U` is incident to a single center vertex `c`, then
   `(G.induce (U : Set V)).vcDim ≤ 1`.
2. **Shifted `2 × 2 × 2` banner construction $U_3(q)$ in $H(3, q)$**: `shiftedCubeBannerSet`
   selects five vertices (a `2 × 2` bottom square together with one vertex directly above its base
   corner) in each of the `(q / 2)²` parity-shifted `2 × 2 × 2` subcubes indexed by
   `(i, ℓ) ∈ Fin (q / 2) × Fin (q / 2)` with first block coordinate `(i + ℓ) % (q / 2)`. For even
   `q`, `4 * #(shiftedCubeBannerSet q) = 5 * q ^ 2` and `#(shiftedCubeBannerSet q) = 5 * q ^ 2 / 4`
   (`four_mul_card_shiftedCubeBannerSet`, `card_shiftedCubeBannerSet`), while component isolation
   across distinct subcubes and bipartite neighborhood nesting inside each `5`-vertex component
   yield induced VC-dimension `1` (`vcDim_induce_shiftedCubeBannerSet`,
   `exists_subset_three_card_five_mul_sq_div_four_vcDim_eq_one`).
3. **Parity hyperplane $U_d'(q)$ and single-point perturbation in $H(d, q)$**: `parityHyperplane`
   defines the modular parity-check hyperplane of cardinality `q ^ (d - 1)`
   (`card_parityHyperplane`), proves it is an independent set in $H(d, q)$
   (`not_adj_of_mem_parityHyperplane`) and therefore has induced VC-dimension `0`
   (`vcDim_induce_parityHyperplane`, `vcDim_induce_parityHyperplane_ne_one`), and constructs the
   single-point perturbation `perturbedParityHyperplane` of cardinality `q ^ (d - 1)` and exact
   induced VC-dimension `1` for all `2 ≤ d` and `2 ≤ q` (`card_perturbedParityHyperplane`,
   `vcDim_induce_perturbedParityHyperplane`, `exists_subset_card_pow_vcDim_eq_one`), together with
   concrete intended-domain witnesses on $H(3, 4)$ and $H(4, 3)$.

## Main declarations

* `Papers.arxiv_2505_14641.vcDim_induce_le_one_of_star`.
* `Papers.arxiv_2505_14641.shiftedCubeBannerSet`,
  `Papers.arxiv_2505_14641.shiftedCubeBannerSet_def`,
  `Papers.arxiv_2505_14641.mem_shiftedCubeBannerSet`,
  `Papers.arxiv_2505_14641.four_mul_card_shiftedCubeBannerSet`,
  `Papers.arxiv_2505_14641.card_shiftedCubeBannerSet`,
  `Papers.arxiv_2505_14641.vcDim_induce_shiftedCubeBannerSet_le_one`,
  `Papers.arxiv_2505_14641.vcDim_induce_shiftedCubeBannerSet`,
  `Papers.arxiv_2505_14641.exists_subset_three_card_five_mul_sq_div_four_vcDim_eq_one`.
* `Papers.arxiv_2505_14641.parityHyperplane`,
  `Papers.arxiv_2505_14641.parityHyperplane_def`,
  `Papers.arxiv_2505_14641.mem_parityHyperplane`,
  `Papers.arxiv_2505_14641.card_parityHyperplane`,
  `Papers.arxiv_2505_14641.not_adj_of_mem_parityHyperplane`,
  `Papers.arxiv_2505_14641.vcDim_induce_parityHyperplane`,
  `Papers.arxiv_2505_14641.vcDim_induce_parityHyperplane_ne_one`.
* `Papers.arxiv_2505_14641.perturbedParityHyperplane`,
  `Papers.arxiv_2505_14641.perturbedParityHyperplane_def`,
  `Papers.arxiv_2505_14641.mem_perturbedParityHyperplane`,
  `Papers.arxiv_2505_14641.card_perturbedParityHyperplane`,
  `Papers.arxiv_2505_14641.vcDim_induce_perturbedParityHyperplane`,
  `Papers.arxiv_2505_14641.exists_subset_card_pow_vcDim_eq_one`.
* `Papers.arxiv_2505_14641.card_shiftedCubeBannerSet_four`,
  `Papers.arxiv_2505_14641.vcDim_induce_shiftedCubeBannerSet_four`,
  `Papers.arxiv_2505_14641.mem_shiftedCubeBannerSet_four_shifted`,
  `Papers.arxiv_2505_14641.notMem_shiftedCubeBannerSet_four_unshifted`,
  `Papers.arxiv_2505_14641.card_parityHyperplane_four_three`,
  `Papers.arxiv_2505_14641.vcDim_induce_parityHyperplane_four_three`,
  `Papers.arxiv_2505_14641.card_perturbedParityHyperplane_four_three`,
  `Papers.arxiv_2505_14641.vcDim_induce_perturbedParityHyperplane_four_three`.

## Source correspondence

Corresponds to `hammingVC.tex` (`arXiv:2505.14641v1`):
* Proposition `\label{sharp3}` and Section 4.1 (Shifted `2 × 2 × 2` subcube construction $U_3(q)$
  in $H(3, q)$ of size $5q^2/4$ and VC-dimension `1` for even $q \ge 4$): `shiftedCubeBannerSet`,
  `four_mul_card_shiftedCubeBannerSet`, `card_shiftedCubeBannerSet`,
  `vcDim_induce_shiftedCubeBannerSet`,
  `exists_subset_three_card_five_mul_sq_div_four_vcDim_eq_one`.
* Proposition `\label{sharp4+}` and Section 4.2 (Subset of $H(d, q)$ of size $q^{d-1}$ and
  VC-dimension `1` for $d, q \ge 2$): `parityHyperplane`, `card_parityHyperplane`,
  `not_adj_of_mem_parityHyperplane`, `vcDim_induce_parityHyperplane`, `vcDim_induce_le_one_of_star`,
  `perturbedParityHyperplane`, `card_perturbedParityHyperplane`,
  `vcDim_induce_perturbedParityHyperplane`, `exists_subset_card_pow_vcDim_eq_one`.

## Formalization Notes

* In `arXiv:2505.14641v1`, Section 4.2 (proof of Proposition `\label{sharp4+}`), the parity
  hyperplane $U_d'(q) = \{(x_1, \dots, x_d) \in \mathbb{Z}_q^d : x_d = \sum_{j=1}^{d-1} x_j\}$ has
  no adjacent vertices in $H(d, q)$, so every vertex has empty induced neighborhood in $U_d'(q)$
  and the induced VC-dimension of $(U_d'(q), n(U_d'(q)))$ is `0` rather than `1`
  (`vcDim_induce_parityHyperplane`, `vcDim_induce_parityHyperplane_ne_one`). Proposition
  `\label{sharp4+}` itself holds as stated for all $d, q \ge 2$: replacing one vertex of
  $U_d'(q)$ by an adjacent off-hyperplane vertex (`perturbedParityHyperplane`) preserves the
  cardinality $q^{d-1}$ while creating a non-empty star subgraph of induced VC-dimension `1`
  (`exists_subset_card_pow_vcDim_eq_one`).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2505_14641

open SimpleGraph

/-! ### 1. General Induced VC-Dimension `≤ 1` Criteria and Star Reduction -/

section StarBound

private lemma vcDim_induce_le_one_of_no_shattered_pair {V : Type*} (G : SimpleGraph V)
    (U : Finset V)
    (hno : ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      ¬ ((∃ uxy ∈ U, G.Adj uxy x ∧ G.Adj uxy y) ∧
         (∃ ux ∈ U, G.Adj ux x ∧ ¬ G.Adj ux y) ∧
         (∃ uy ∈ U, ¬ G.Adj uy x ∧ G.Adj uy y))) :
    (G.induce (U : Set V)).vcDim ≤ 1 := by
  classical
  rw [vcDim_induce_eq_induceNeighborFamily_vcDim]
  rcases (induceNeighborFamily G U).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · obtain ⟨W, hWcard, hWshat⟩ := Finset.exists_shatters_card_eq_vcDim hne
    rw [← hWcard]
    by_contra hgt
    push Not at hgt
    obtain ⟨P, hPW, hP2⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
    have hPshat : (induceNeighborFamily G U).Shatters P := hWshat.mono_right hPW
    have hPU : P ⊆ U := subset_of_shatters_induceNeighborFamily hPshat
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP2
    have hxU : x ∈ U := hPU (by simp)
    have hyU : y ∈ U := hPU (by simp)
    rw [shatters_induceNeighborFamily_iff hPU] at hPshat
    obtain ⟨uxy, huxyU, huxy_eq⟩ := hPshat {x, y} (subset_refl _)
    obtain ⟨ux, huxU, hux_eq⟩ := hPshat {x} (by simp)
    obtain ⟨uy, huyU, huy_eq⟩ := hPshat {y} (by simp)
    have huxyx : G.Adj uxy x :=
      (Finset.mem_filter.mp (huxy_eq.symm ▸ Finset.mem_insert_self x {y})).2
    have huxyy : G.Adj uxy y :=
      (Finset.mem_filter.mp
        (huxy_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
    have huxx : G.Adj ux x :=
      (Finset.mem_filter.mp (hux_eq.symm ▸ Finset.mem_singleton_self x)).2
    have hnuxy : ¬ G.Adj ux y := fun hadj ↦ by
      have hm : y ∈ ({x} : Finset V) :=
        hux_eq ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self y), hadj⟩
      exact hxy (Finset.mem_singleton.mp hm).symm
    have huyy : G.Adj uy y :=
      (Finset.mem_filter.mp (huy_eq.symm ▸ Finset.mem_singleton_self y)).2
    have hnuyx : ¬ G.Adj uy x := fun hadj ↦ by
      have hm : x ∈ ({y} : Finset V) :=
        huy_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_insert_self x {y}, hadj⟩
      exact hxy (Finset.mem_singleton.mp hm)
    exact hno x hxU y hyU hxy ⟨⟨uxy, huxyU, huxyx, huxyy⟩, ⟨ux, huxU, huxx, hnuxy⟩,
      ⟨uy, huyU, hnuyx, huyy⟩⟩

/-- If `U \ {c}` is an independent set in `G` (so every edge inside `U` is incident to `c`), then
the induced subgraph of `G` on `U` has VC-dimension at most `1`. -/
theorem vcDim_induce_le_one_of_star {V : Type*} (G : SimpleGraph V) (U : Finset V) (c : V)
    (hstar : ∀ u ∈ U, ∀ v ∈ U, u ≠ c → v ≠ c → ¬ G.Adj u v) :
    (G.induce (U : Set V)).vcDim ≤ 1 := by
  refine vcDim_induce_le_one_of_no_shattered_pair G U fun x hxU y hyU hxy ↦ ?_
  rintro ⟨⟨uxy, huxyU, huxyx, huxyy⟩, ⟨ux, huxU, huxx, _⟩, ⟨uy, huyU, hnuyx, huyy⟩⟩
  by_cases hxc : x = c
  · subst hxc
    exact hstar uxy huxyU y hyU (G.ne_of_adj huxyx) hxy.symm huxyy
  · by_cases hyc : y = c
    · subst hyc
      exact hstar uxy huxyU x hxU (G.ne_of_adj huxyy) hxy huxyx
    · have hux_eq : ux = c := by_contra fun huxc ↦ hstar ux huxU x hxU huxc hxc huxx
      have huy_eq : uy = c := by_contra fun huyc ↦ hstar uy huyU y hyU huyc hyc huyy
      exact hnuyx (huy_eq.symm ▸ hux_eq ▸ huxx)

private lemma eq_of_add_mod_eq {a b c m : ℕ} (ha : a < m) (hb : b < m) (hc : c < m)
    (h : (a + c) % m = (b + c) % m) : a = b := by
  have hac : (a + c) % m = if a + c < m then a + c else a + c - m := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · conv_lhs => rw [show a + c = (a + c - m) + m by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hbc : (b + c) % m = if b + c < m then b + c else b + c - m := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · conv_lhs => rw [show b + c = (b + c - m) + m by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hac, hbc] at h
  split_ifs at h <;> omega

end StarBound

/-! ### 2. Shifted `2 × 2 × 2` Banner Set $U_3(q)$ in $H(3, q)$ -/

section ShiftedCubeBanner

/-- The shifted `2 × 2 × 2` banner subset $U_3(q) \subseteq \mathbb{Z}_q^3$ in $H(3, q)$, selecting
the four bottom-layer vertices together with the single top-layer vertex above `(0, 0, 0)` inside
each `2 × 2 × 2` subcube whose block coordinates `(bx, i, ℓ) ∈ Fin (q / 2)³` satisfy the modular
shift `bx = (i + ℓ) % (q / 2)`. -/
def shiftedCubeBannerSet (q : ℕ) : Finset (Fin 3 → Fin q) :=
  Finset.univ.filter fun x ↦
    (x 0).val / 2 < q / 2 ∧
    (x 1).val / 2 < q / 2 ∧
    (x 2).val / 2 < q / 2 ∧
    (x 0).val / 2 = ((x 1).val / 2 + (x 2).val / 2) % (q / 2) ∧
    ((x 2).val % 2 = 0 ∨ ((x 0).val % 2 = 0 ∧ (x 1).val % 2 = 0))

/-- Definitional expansion of `shiftedCubeBannerSet`. -/
theorem shiftedCubeBannerSet_def (q : ℕ) :
    shiftedCubeBannerSet q =
      Finset.univ.filter fun x ↦
        (x 0).val / 2 < q / 2 ∧
        (x 1).val / 2 < q / 2 ∧
        (x 2).val / 2 < q / 2 ∧
        (x 0).val / 2 = ((x 1).val / 2 + (x 2).val / 2) % (q / 2) ∧
        ((x 2).val % 2 = 0 ∨ ((x 0).val % 2 = 0 ∧ (x 1).val % 2 = 0)) := rfl

@[simp, grind =]
theorem mem_shiftedCubeBannerSet {q : ℕ} {x : Fin 3 → Fin q} :
    x ∈ shiftedCubeBannerSet q ↔
      (x 0).val / 2 < q / 2 ∧
      (x 1).val / 2 < q / 2 ∧
      (x 2).val / 2 < q / 2 ∧
      (x 0).val / 2 = ((x 1).val / 2 + (x 2).val / 2) % (q / 2) ∧
      ((x 2).val % 2 = 0 ∨ ((x 0).val % 2 = 0 ∧ (x 1).val % 2 = 0)) := by
  simp [shiftedCubeBannerSet_def]

private lemma fin_three_eq_or (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 :=
  match k with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr rfl)

private lemma forall_fin_three {P : Fin 3 → Prop} :
    (∀ k : Fin 3, P k) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ k ↦ by
    rcases fin_three_eq_or k with rfl | rfl | rfl <;> assumption⟩

private lemma card_shiftedCubeBannerSet_eq_five_mul_div_two_sq (q : ℕ) :
    #(shiftedCubeBannerSet q) = 5 * (q / 2) ^ 2 := by
  rcases Nat.eq_zero_or_pos (q / 2) with hm0 | hm
  · have hemp : shiftedCubeBannerSet q = ∅ := by
      ext x
      simp [hm0]
    simp [hemp, hm0]
  · set m := q / 2
    have h2m : 2 * m ≤ q := Nat.mul_div_le q 2
    let pat : Finset (Fin 2 × Fin 2 × Fin 2) :=
      Finset.univ.filter fun b ↦ b.2.2.val = 0 ∨ (b.1.val = 0 ∧ b.2.1.val = 0)
    have hpat : #pat = 5 := by decide
    let mkPt : (Fin m × Fin m) × (Fin 2 × Fin 2 × Fin 2) → (Fin 3 → Fin q) :=
      fun ⟨⟨i, l⟩, ⟨dx, dy, dz⟩⟩ ↦
        ![⟨2 * ((i.val + l.val) % m) + dx.val, by have := Nat.mod_lt (i.val + l.val) hm; omega⟩,
          ⟨2 * i.val + dy.val, by omega⟩,
          ⟨2 * l.val + dz.val, by omega⟩]
    have hinj : Function.Injective mkPt := by
      rintro ⟨⟨i₁, l₁⟩, ⟨dx₁, dy₁, dz₁⟩⟩ ⟨⟨i₂, l₂⟩, ⟨dx₂, dy₂, dz₂⟩⟩ hEq
      have h0 : 2 * ((i₁.val + l₁.val) % m) + dx₁.val =
          2 * ((i₂.val + l₂.val) % m) + dx₂.val := congrArg Fin.val (congrFun hEq 0)
      have h1 : 2 * i₁.val + dy₁.val = 2 * i₂.val + dy₂.val := congrArg Fin.val (congrFun hEq 1)
      have h2 : 2 * l₁.val + dz₁.val = 2 * l₂.val + dz₂.val := congrArg Fin.val (congrFun hEq 2)
      have hi : i₁ = i₂ := Fin.ext (by omega)
      have hl : l₁ = l₂ := Fin.ext (by omega)
      subst hi hl
      have hdx : dx₁ = dx₂ := Fin.ext (by omega)
      have hdy : dy₁ = dy₂ := Fin.ext (by omega)
      have hdz : dz₁ = dz₂ := Fin.ext (by omega)
      simp [hdx, hdy, hdz]
    have hmap : (((Finset.univ : Finset (Fin m × Fin m)) ×ˢ pat).map ⟨mkPt, hinj⟩) =
        shiftedCubeBannerSet q := by
      ext x
      simp only [Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and, pat,
        Finset.mem_filter, Function.Embedding.coeFn_mk, mem_shiftedCubeBannerSet]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨⟨i, l⟩, ⟨dx, dy, dz⟩⟩, hbits, rfl⟩
        have hbits' : dz.val = 0 ∨ (dx.val = 0 ∧ dy.val = 0) := hbits
        have hmod : (i.val + l.val) % m < m := Nat.mod_lt _ hm
        have hv0 : (mkPt ((i, l), (dx, dy, dz)) 0).val = 2 * ((i.val + l.val) % m) + dx.val := rfl
        have hv1 : (mkPt ((i, l), (dx, dy, dz)) 1).val = 2 * i.val + dy.val := rfl
        have hv2 : (mkPt ((i, l), (dx, dy, dz)) 2).val = 2 * l.val + dz.val := rfl
        rw [hv0, hv1, hv2]
        refine ⟨by omega, by omega, by omega, ?_, by omega⟩
        have hd0 : (2 * ((i.val + l.val) % m) + dx.val) / 2 = (i.val + l.val) % m := by omega
        have hd1 : (2 * i.val + dy.val) / 2 = i.val := by omega
        have hd2 : (2 * l.val + dz.val) / 2 = l.val := by omega
        rw [hd0, hd1, hd2]
      · rintro ⟨hx0, hx1, hx2, hxmod, hxpat⟩
        refine ⟨((⟨(x 1).val / 2, hx1⟩, ⟨(x 2).val / 2, hx2⟩),
          (⟨(x 0).val % 2, by omega⟩, ⟨(x 1).val % 2, by omega⟩, ⟨(x 2).val % 2, by omega⟩)),
          hxpat, funext <| forall_fin_three.mpr ⟨?_, ?_, ?_⟩⟩
        · exact Fin.ext (show 2 * (((x 1).val / 2 + (x 2).val / 2) % m) + (x 0).val % 2 =
            (x 0).val by rw [← hxmod]; omega)
        · exact Fin.ext (show 2 * ((x 1).val / 2) + (x 1).val % 2 = (x 1).val by omega)
        · exact Fin.ext (show 2 * ((x 2).val / 2) + (x 2).val % 2 = (x 2).val by omega)
    rw [← hmap, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, hpat]
    ring

/-- For every even natural number `q`, four times the cardinality of `shiftedCubeBannerSet q`
equals `5 * q ^ 2`. -/
theorem four_mul_card_shiftedCubeBannerSet {q : ℕ} (heven : Even q) :
    4 * #(shiftedCubeBannerSet q) = 5 * q ^ 2 := by
  rw [card_shiftedCubeBannerSet_eq_five_mul_div_two_sq]
  obtain ⟨m, rfl⟩ := heven
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv]
  ring

/-- For every even natural number `q`, `shiftedCubeBannerSet q` has exact cardinality
`5 * q ^ 2 / 4` (with `4 ∣ 5 * q ^ 2`). -/
theorem card_shiftedCubeBannerSet {q : ℕ} (heven : Even q) :
    #(shiftedCubeBannerSet q) = 5 * q ^ 2 / 4 := by
  have h4 := four_mul_card_shiftedCubeBannerSet heven
  omega

private lemma same_block_of_adj {q : ℕ} {u v : Fin 3 → Fin q}
    (hu : u ∈ shiftedCubeBannerSet q) (hv : v ∈ shiftedCubeBannerSet q)
    (hadj : (uniformHammingGraph 3 q).Adj u v) :
    ∀ k : Fin 3, (u k).val / 2 = (v k).val / 2 := by
  obtain ⟨hu0, hu1, hu2, humod, -⟩ := mem_shiftedCubeBannerSet.mp hu
  obtain ⟨hv0, hv1, hv2, hvmod, -⟩ := mem_shiftedCubeBannerSet.mp hv
  obtain ⟨i, -, heq⟩ := uniformHammingGraph_adj.mp hadj
  rw [forall_fin_three]
  rcases fin_three_eq_or i with rfl | rfl | rfl
  · have h1 : u 1 = v 1 := heq 1 (by decide)
    have h2 : u 2 = v 2 := heq 2 (by decide)
    refine ⟨?_, by rw [h1], by rw [h2]⟩
    rw [humod, hvmod, h1, h2]
  · have h0 : u 0 = v 0 := heq 0 (by decide)
    have h2 : u 2 = v 2 := heq 2 (by decide)
    refine ⟨by rw [h0], ?_, by rw [h2]⟩
    exact eq_of_add_mod_eq hu1 hv1 hu2 (by rw [← humod, h0, hvmod, h2])
  · have h0 : u 0 = v 0 := heq 0 (by decide)
    have h1 : u 1 = v 1 := heq 1 (by decide)
    refine ⟨by rw [h0], by rw [h1], ?_⟩
    exact eq_of_add_mod_eq hu2 hv2 hu1
      (by rw [add_comm ((u 2).val / 2), ← humod, h0, hvmod, ← h1, add_comm])

private lemma bit_parity_ne_of_adj {q : ℕ} {u v : Fin 3 → Fin q}
    (hu : u ∈ shiftedCubeBannerSet q) (hv : v ∈ shiftedCubeBannerSet q)
    (hadj : (uniformHammingGraph 3 q).Adj u v) :
    ((u 0).val % 2 + (u 1).val % 2 + (u 2).val % 2) % 2 ≠
      ((v 0).val % 2 + (v 1).val % 2 + (v 2).val % 2) % 2 := by
  have hblk := same_block_of_adj hu hv hadj
  obtain ⟨i, hne, heq⟩ := uniformHammingGraph_adj.mp hadj
  have hrem_ne : (u i).val % 2 ≠ (v i).val % 2 := fun hrem ↦ hne <| Fin.ext <| by
    have hdiv := hblk i
    omega
  rcases fin_three_eq_or i with rfl | rfl | rfl
  · have h1 : u 1 = v 1 := heq 1 (by decide)
    have h2 : u 2 = v 2 := heq 2 (by decide)
    rw [h1, h2]
    omega
  · have h0 : u 0 = v 0 := heq 0 (by decide)
    have h2 : u 2 = v 2 := heq 2 (by decide)
    rw [h0, h2]
    omega
  · have h0 : u 0 = v 0 := heq 0 (by decide)
    have h1 : u 1 = v 1 := heq 1 (by decide)
    rw [h0, h1]
    omega

private lemma adj_of_same_block_zero_bits_odd_parity {q : ℕ} {u v : Fin 3 → Fin q}
    (hblk : ∀ k : Fin 3, (u k).val / 2 = (v k).val / 2)
    (hu0 : (u 0).val % 2 = 0 ∧ (u 1).val % 2 = 0 ∧ (u 2).val % 2 = 0)
    (hv : v ∈ shiftedCubeBannerSet q)
    (hvodd : ((v 0).val % 2 + (v 1).val % 2 + (v 2).val % 2) % 2 = 1) :
    (uniformHammingGraph 3 q).Adj u v := by
  obtain ⟨-, -, -, -, hvpat⟩ := mem_shiftedCubeBannerSet.mp hv
  have hcases :
      ((v 0).val % 2 = 1 ∧ (v 1).val % 2 = 0 ∧ (v 2).val % 2 = 0) ∨
      ((v 0).val % 2 = 0 ∧ (v 1).val % 2 = 1 ∧ (v 2).val % 2 = 0) ∨
      ((v 0).val % 2 = 0 ∧ (v 1).val % 2 = 0 ∧ (v 2).val % 2 = 1) := by omega
  have hblk0 := hblk 0
  have hblk1 := hblk 1
  have hblk2 := hblk 2
  rcases hcases with ⟨hv0, hv1, hv2⟩ | ⟨hv0, hv1, hv2⟩ | ⟨hv0, hv1, hv2⟩
  · refine uniformHammingGraph_adj.mpr ⟨0, fun h ↦ by have := congrArg Fin.val h; omega, ?_⟩
    exact forall_fin_three.mpr ⟨fun h ↦ (h rfl).elim, fun _ ↦ Fin.ext (by omega),
      fun _ ↦ Fin.ext (by omega)⟩
  · refine uniformHammingGraph_adj.mpr ⟨1, fun h ↦ by have := congrArg Fin.val h; omega, ?_⟩
    exact forall_fin_three.mpr ⟨fun _ ↦ Fin.ext (by omega), fun h ↦ (h rfl).elim,
      fun _ ↦ Fin.ext (by omega)⟩
  · refine uniformHammingGraph_adj.mpr ⟨2, fun h ↦ by have := congrArg Fin.val h; omega, ?_⟩
    exact forall_fin_three.mpr ⟨fun _ ↦ Fin.ext (by omega), fun _ ↦ Fin.ext (by omega),
      fun h ↦ (h rfl).elim⟩

private lemma even_bits_cases {q : ℕ} {u : Fin 3 → Fin q}
    (hu : u ∈ shiftedCubeBannerSet q)
    (hueven : ((u 0).val % 2 + (u 1).val % 2 + (u 2).val % 2) % 2 = 0) :
    ((u 0).val % 2 = 0 ∧ (u 1).val % 2 = 0 ∧ (u 2).val % 2 = 0) ∨
      ((u 0).val % 2 = 1 ∧ (u 1).val % 2 = 1 ∧ (u 2).val % 2 = 0) := by
  obtain ⟨-, -, -, -, hupat⟩ := mem_shiftedCubeBannerSet.mp hu
  omega

private lemma eq_of_same_block_same_bits {q : ℕ} {u v : Fin 3 → Fin q}
    (hblk : ∀ k : Fin 3, (u k).val / 2 = (v k).val / 2)
    (hbits : ∀ k : Fin 3, (u k).val % 2 = (v k).val % 2) : u = v :=
  funext fun k ↦ Fin.ext (by have := hblk k; have := hbits k; omega)

/-- For every `q : ℕ`, the induced subgraph of $H(3, q)$ on `shiftedCubeBannerSet q` has
VC-dimension at most `1`. -/
theorem vcDim_induce_shiftedCubeBannerSet_le_one (q : ℕ) :
    ((uniformHammingGraph 3 q).induce
      (shiftedCubeBannerSet q : Set (Fin 3 → Fin q))).vcDim ≤ 1 := by
  refine vcDim_induce_le_one_of_no_shattered_pair (uniformHammingGraph 3 q)
    (shiftedCubeBannerSet q) fun x hxU y hyU hxy ↦ ?_
  rintro ⟨⟨uxy, huxyU, huxyx, huxyy⟩, ⟨ux, huxU, huxx, hnuxy⟩, ⟨uy, huyU, hnuyx, huyy⟩⟩
  have hblk_uxy_x := same_block_of_adj huxyU hxU huxyx
  have hblk_uxy_y := same_block_of_adj huxyU hyU huxyy
  have hblk_xy : ∀ k : Fin 3, (x k).val / 2 = (y k).val / 2 :=
    fun k ↦ (hblk_uxy_x k).symm.trans (hblk_uxy_y k)
  have hblk_ux_x := same_block_of_adj huxU hxU huxx
  have hblk_uy_y := same_block_of_adj huyU hyU huyy
  have hp_uxy_x := bit_parity_ne_of_adj huxyU hxU huxyx
  have hp_uxy_y := bit_parity_ne_of_adj huxyU hyU huxyy
  have hp_ux_x := bit_parity_ne_of_adj huxU hxU huxx
  have hp_uy_y := bit_parity_ne_of_adj huyU hyU huyy
  have hpx_eq_py :
      ((x 0).val % 2 + (x 1).val % 2 + (x 2).val % 2) % 2 =
        ((y 0).val % 2 + (y 1).val % 2 + (y 2).val % 2) % 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one ((x 0).val % 2 + (x 1).val % 2 + (x 2).val % 2) with hpx | hpx
  · have hpy : ((y 0).val % 2 + (y 1).val % 2 + (y 2).val % 2) % 2 = 0 := hpx_eq_py.symm.trans hpx
    rcases even_bits_cases hxU hpx with hx0 | hx1 <;>
      rcases even_bits_cases hyU hpy with hy0 | hy1
    · exact hxy (eq_of_same_block_same_bits hblk_xy
        (forall_fin_three.mpr ⟨by omega, by omega, by omega⟩))
    · have huy_odd : ((uy 0).val % 2 + (uy 1).val % 2 + (uy 2).val % 2) % 2 = 1 := by omega
      have hblk_x_uy : ∀ k : Fin 3, (x k).val / 2 = (uy k).val / 2 :=
        fun k ↦ (hblk_xy k).trans (hblk_uy_y k).symm
      exact hnuyx ((adj_of_same_block_zero_bits_odd_parity hblk_x_uy hx0 huyU huy_odd).symm)
    · have hux_odd : ((ux 0).val % 2 + (ux 1).val % 2 + (ux 2).val % 2) % 2 = 1 := by omega
      have hblk_y_ux : ∀ k : Fin 3, (y k).val / 2 = (ux k).val / 2 :=
        fun k ↦ (hblk_xy k).symm.trans (hblk_ux_x k).symm
      exact hnuxy ((adj_of_same_block_zero_bits_odd_parity hblk_y_ux hy0 huxU hux_odd).symm)
    · exact hxy (eq_of_same_block_same_bits hblk_xy
        (forall_fin_three.mpr ⟨by omega, by omega, by omega⟩))
  · have hpy : ((y 0).val % 2 + (y 1).val % 2 + (y 2).val % 2) % 2 = 1 := hpx_eq_py.symm.trans hpx
    have hux_even : ((ux 0).val % 2 + (ux 1).val % 2 + (ux 2).val % 2) % 2 = 0 := by omega
    have huy_even : ((uy 0).val % 2 + (uy 1).val % 2 + (uy 2).val % 2) % 2 = 0 := by omega
    have hblk_ux_y : ∀ k : Fin 3, (ux k).val / 2 = (y k).val / 2 :=
      fun k ↦ (hblk_ux_x k).trans (hblk_xy k)
    have hblk_uy_x : ∀ k : Fin 3, (uy k).val / 2 = (x k).val / 2 :=
      fun k ↦ (hblk_uy_y k).trans (hblk_xy k).symm
    have hux_bits : (ux 0).val % 2 = 1 ∧ (ux 1).val % 2 = 1 ∧ (ux 2).val % 2 = 0 := by
      rcases even_bits_cases huxU hux_even with hux0 | hux1
      · exact (hnuxy (adj_of_same_block_zero_bits_odd_parity hblk_ux_y hux0 hyU hpy)).elim
      · exact hux1
    have huy_bits : (uy 0).val % 2 = 1 ∧ (uy 1).val % 2 = 1 ∧ (uy 2).val % 2 = 0 := by
      rcases even_bits_cases huyU huy_even with huy0 | huy1
      · exact (hnuyx (adj_of_same_block_zero_bits_odd_parity hblk_uy_x huy0 hxU hpx)).elim
      · exact huy1
    have hux_eq_uy : ux = uy := eq_of_same_block_same_bits
      (fun k ↦ (hblk_ux_y k).trans (hblk_uy_y k).symm)
      (forall_fin_three.mpr ⟨by omega, by omega, by omega⟩)
    exact hnuyx (hux_eq_uy ▸ huxx)

/-- For every `q ≥ 2`, the induced subgraph of $H(3, q)$ on `shiftedCubeBannerSet q` has exact
VC-dimension `1`. -/
theorem vcDim_induce_shiftedCubeBannerSet {q : ℕ} (hq : 2 ≤ q) :
    ((uniformHammingGraph 3 q).induce
      (shiftedCubeBannerSet q : Set (Fin 3 → Fin q))).vcDim = 1 := by
  apply le_antisymm (vcDim_induce_shiftedCubeBannerSet_le_one q)
  let p₀ : Fin 3 → Fin q := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
  let p₁ : Fin 3 → Fin q := ![⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
  have hq2 : 0 < q / 2 := by omega
  have hp₀ : p₀ ∈ shiftedCubeBannerSet q := by
    rw [mem_shiftedCubeBannerSet]
    simp [p₀, hq2]
  have hp₁ : p₁ ∈ shiftedCubeBannerSet q := by
    rw [mem_shiftedCubeBannerSet]
    simp [p₁, hq2]
  have hadj : (uniformHammingGraph 3 q).Adj p₀ p₁ := by
    refine uniformHammingGraph_adj.mpr ⟨0, by simp [p₀, p₁], ?_⟩
    exact forall_fin_three.mpr ⟨fun h ↦ (h rfl).elim, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact one_le_vcDim_induce_of_adj hp₀ hp₁ hadj

/-- Given an even natural number `q ≥ 4`, there exists a subset `U` of the vertices of $H(3, q)$ of
cardinality `5 * q ^ 2 / 4` (with `4 * #U = 5 * q ^ 2`) whose induced subgraph has VC-dimension
`1`. -/
theorem exists_subset_three_card_five_mul_sq_div_four_vcDim_eq_one {q : ℕ} (hq : 4 ≤ q)
    (heven : Even q) :
    ∃ U : Finset (Fin 3 → Fin q),
      #U = 5 * q ^ 2 / 4 ∧
        ((uniformHammingGraph 3 q).induce (U : Set (Fin 3 → Fin q))).vcDim = 1 :=
  ⟨shiftedCubeBannerSet q, card_shiftedCubeBannerSet heven,
    vcDim_induce_shiftedCubeBannerSet (by omega)⟩

end ShiftedCubeBanner

/-! ### 3. Parity Hyperplane $U_d'(q)$ and Single-Point Perturbation in $H(d, q)$ -/

section ParityHyperplane

/-- The modular parity hyperplane
$U_d'(q) = \{x \in \mathbb{Z}_q^d : x_{d-1} \equiv \sum_{j < d - 1} x_j \pmod q\}$ in $H(d, q)$. -/
def parityHyperplane (d q : ℕ) : Finset (Fin d → Fin q) :=
  Finset.univ.filter fun x ↦
    ∀ h : 1 ≤ d, (x ⟨d - 1, by omega⟩).val = (∑ j : Fin (d - 1), (x ⟨j.val, by omega⟩).val) % q

/-- Definitional expansion of `parityHyperplane`. -/
theorem parityHyperplane_def (d q : ℕ) :
    parityHyperplane d q =
      Finset.univ.filter fun x ↦
        ∀ h : 1 ≤ d,
          (x ⟨d - 1, by omega⟩).val = (∑ j : Fin (d - 1), (x ⟨j.val, by omega⟩).val) % q := rfl

@[simp, grind =]
theorem mem_parityHyperplane {d q : ℕ} {x : Fin d → Fin q} :
    x ∈ parityHyperplane d q ↔
      ∀ h : 1 ≤ d,
        (x ⟨d - 1, by omega⟩).val = (∑ j : Fin (d - 1), (x ⟨j.val, by omega⟩).val) % q := by
  simp [parityHyperplane_def]

/-- For `1 ≤ d` and `1 ≤ q`, the parity hyperplane `parityHyperplane d q` has cardinality
`q ^ (d - 1)`. -/
theorem card_parityHyperplane {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) :
    #(parityHyperplane d q) = q ^ (d - 1) := by
  let extWord : (Fin (d - 1) → Fin q) → (Fin d → Fin q) := fun y i ↦
    if hi : i.val < d - 1 then y ⟨i.val, hi⟩
    else ⟨(∑ j : Fin (d - 1), (y j).val) % q, Nat.mod_lt _ hq⟩
  have hinj : Function.Injective extWord := fun y₁ y₂ hEq ↦ funext fun j ↦ by
    simpa only [extWord, j.isLt, ↓reduceDIte] using congrFun hEq ⟨j.val, by omega⟩
  have hmap : (Finset.univ : Finset (Fin (d - 1) → Fin q)).map ⟨extWord, hinj⟩ =
      parityHyperplane d q := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
      mem_parityHyperplane]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl⟩ _
      have hsum : (∑ j : Fin (d - 1), (extWord y ⟨j.val, by omega⟩).val) =
          ∑ j : Fin (d - 1), (y j).val :=
        Finset.sum_congr rfl fun j _ ↦ by simp only [extWord, j.isLt, ↓reduceDIte]
      simp only [extWord, lt_irrefl (d - 1), ↓reduceDIte, hsum]
    · intro hx
      refine ⟨fun j ↦ x ⟨j.val, by omega⟩, funext fun i ↦ ?_⟩
      by_cases hi : i.val < d - 1
      · simp only [extWord, hi, ↓reduceDIte]
      · have hi_eq : i = ⟨d - 1, by omega⟩ := Fin.ext (show i.val = d - 1 by omega)
        simp only [extWord, hi, ↓reduceDIte]
        rw [hi_eq]
        exact Fin.ext (hx hd).symm
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

/-- No two vertices in `parityHyperplane d q` are adjacent in `uniformHammingGraph d q`. -/
theorem not_adj_of_mem_parityHyperplane {d q : ℕ} {x y : Fin d → Fin q}
    (hx : x ∈ parityHyperplane d q) (hy : y ∈ parityHyperplane d q) :
    ¬ (uniformHammingGraph d q).Adj x y := by
  rintro ⟨i, hne, heq⟩
  have hd : 1 ≤ d := Nat.succ_le_of_lt i.pos
  have hq : 0 < q := (x i).pos
  have hx_eq := mem_parityHyperplane.mp hx hd
  have hy_eq := mem_parityHyperplane.mp hy hd
  by_cases hi : i.val = d - 1
  · have hi_fin : i = ⟨d - 1, by omega⟩ := Fin.ext hi
    have hsum : (∑ j : Fin (d - 1), (x ⟨j.val, by omega⟩).val) =
        ∑ j : Fin (d - 1), (y ⟨j.val, by omega⟩).val :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [heq ⟨j.val, by omega⟩ (fun h ↦ by have hv : j.val = i.val := congrArg Fin.val h; omega)]
    exact hne (hi_fin ▸ Fin.ext (by rw [hx_eq, hy_eq, hsum]))
  · let j₀ : Fin (d - 1) := ⟨i.val, by omega⟩
    have hlast : x ⟨d - 1, by omega⟩ = y ⟨d - 1, by omega⟩ :=
      heq ⟨d - 1, by omega⟩ (fun h ↦ hi (congrArg Fin.val h).symm)
    let rest := ∑ j ∈ Finset.univ.erase j₀, (x ⟨j.val, by omega⟩).val
    have hx_sum : (∑ j : Fin (d - 1), (x ⟨j.val, by omega⟩).val) = (x i).val + rest := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hy_sum : (∑ j : Fin (d - 1), (y ⟨j.val, by omega⟩).val) = (y i).val + rest := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      refine congrArg ((y i).val + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
      have hj_ne : j ≠ j₀ := Finset.ne_of_mem_erase hj
      rw [heq ⟨j.val, by omega⟩ (fun h ↦ by
        have hv : j.val = i.val := congrArg Fin.val h
        exact hj_ne (Fin.ext hv))]
    have hmod : ((x i).val + rest % q) % q = ((y i).val + rest % q) % q := by
      have hmx : ((x i).val + rest % q) % q = ((x i).val + rest) % q := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hmy : ((y i).val + rest % q) % q = ((y i).val + rest) % q := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmx, hmy, ← hx_sum, ← hy_sum, ← hx_eq, ← hy_eq, hlast]
    exact hne (Fin.ext (eq_of_add_mod_eq (x i).isLt (y i).isLt (Nat.mod_lt _ hq) hmod))

/-- The induced subgraph of `uniformHammingGraph d q` on `parityHyperplane d q` has VC-dimension
`0` because `parityHyperplane d q` is an independent set. -/
theorem vcDim_induce_parityHyperplane (d q : ℕ) :
    ((uniformHammingGraph d q).induce (parityHyperplane d q : Set (Fin d → Fin q))).vcDim = 0 :=
  (vcDim_induce_eq_zero_iff _ _).mpr fun _ hx _ hy ↦ not_adj_of_mem_parityHyperplane hx hy

/-- For every `d ≥ 2` and `q ≥ 2`, the unperturbed parity hyperplane `parityHyperplane d q` has
cardinality `q ^ (d - 1)` yet induced VC-dimension `0` (in particular, not `1`). -/
theorem vcDim_induce_parityHyperplane_ne_one {d q : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q) :
    #(parityHyperplane d q) = q ^ (d - 1) ∧
      ((uniformHammingGraph d q).induce (parityHyperplane d q : Set (Fin d → Fin q))).vcDim = 0 ∧
      ((uniformHammingGraph d q).induce (parityHyperplane d q : Set (Fin d → Fin q))).vcDim ≠ 1 :=
  ⟨card_parityHyperplane (by omega) (by omega), vcDim_induce_parityHyperplane d q,
    by rw [vcDim_induce_parityHyperplane]; decide⟩

/-- Single-point perturbation of `parityHyperplane d q` for `2 ≤ d` and `2 ≤ q`,
replacing the parity-hyperplane word having `1` in coordinates `0` and `d - 1` (and `0` elsewhere)
by the off-hyperplane word having `1` only in coordinate `d - 1` (and `0` elsewhere); falls back to
`parityHyperplane d q` outside `2 ≤ d ∧ 2 ≤ q`. -/
def perturbedParityHyperplane (d q : ℕ) : Finset (Fin d → Fin q) :=
  if h : 2 ≤ d ∧ 2 ≤ q then
    insert (fun i : Fin d ↦ if i.val = d - 1 then ⟨1, h.2⟩ else ⟨0, by omega⟩)
      ((parityHyperplane d q).erase
        (fun i : Fin d ↦ if i.val = 0 ∨ i.val = d - 1 then ⟨1, h.2⟩ else ⟨0, by omega⟩))
  else
    parityHyperplane d q

/-- Definitional expansion of `perturbedParityHyperplane`. -/
theorem perturbedParityHyperplane_def (d q : ℕ) :
    perturbedParityHyperplane d q =
      if h : 2 ≤ d ∧ 2 ≤ q then
        insert (fun i : Fin d ↦ if i.val = d - 1 then ⟨1, h.2⟩ else ⟨0, by omega⟩)
          ((parityHyperplane d q).erase
            (fun i : Fin d ↦ if i.val = 0 ∨ i.val = d - 1 then ⟨1, h.2⟩ else ⟨0, by omega⟩))
      else
        parityHyperplane d q := rfl

@[simp, grind =]
theorem mem_perturbedParityHyperplane {d q : ℕ} {x : Fin d → Fin q} :
    x ∈ perturbedParityHyperplane d q ↔
      if h : 2 ≤ d ∧ 2 ≤ q then
        x = (fun i : Fin d ↦ if i.val = d - 1 then ⟨1, h.2⟩ else ⟨0, by omega⟩) ∨
          (x ≠ (fun i : Fin d ↦ if i.val = 0 ∨ i.val = d - 1 then ⟨1, h.2⟩ else ⟨0, by omega⟩) ∧
            x ∈ parityHyperplane d q)
      else
        x ∈ parityHyperplane d q := by
  rw [perturbedParityHyperplane_def]
  split_ifs with h
  · simp
  · rfl

private lemma pOld_mem_parityHyperplane {d q : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q) :
    (fun i : Fin d ↦ if i.val = 0 ∨ i.val = d - 1 then ⟨1, hq⟩ else ⟨0, by omega⟩) ∈
      parityHyperplane d q := by
  rw [mem_parityHyperplane]
  intro _
  let j₀ : Fin (d - 1) := ⟨0, by omega⟩
  have hsum : (∑ j : Fin (d - 1),
      ((if j.val = 0 ∨ j.val = d - 1 then (⟨1, hq⟩ : Fin q) else ⟨0, by omega⟩)).val) = 1 := by
    rw [Finset.sum_eq_single j₀]
    · simp [j₀]
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
      have hjd : j.val ≠ d - 1 := by omega
      simp [hj0, hjd]
    · intro hj₀
      exact (hj₀ (Finset.mem_univ j₀)).elim
  simp only [or_true, ↓reduceIte, hsum, Nat.mod_eq_of_lt hq]

private lemma pNew_notMem_parityHyperplane {d q : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q) :
    (fun i : Fin d ↦ if i.val = d - 1 then ⟨1, hq⟩ else ⟨0, by omega⟩) ∉
      parityHyperplane d q := by
  rw [mem_parityHyperplane]
  intro hall
  have hEq := hall (by omega)
  have hsum : (∑ j : Fin (d - 1),
      ((if j.val = d - 1 then (⟨1, hq⟩ : Fin q) else ⟨0, by omega⟩)).val) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hjd : j.val ≠ d - 1 := by omega
      simp [hjd]
  simp [hsum] at hEq

/-- For `2 ≤ d` and `2 ≤ q`, `perturbedParityHyperplane d q` has cardinality `q ^ (d - 1)`. -/
theorem card_perturbedParityHyperplane {d q : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q) :
    #(perturbedParityHyperplane d q) = q ^ (d - 1) := by
  rw [perturbedParityHyperplane_def]
  simp only [hd, hq, and_self, ↓reduceDIte]
  have hpOld := pOld_mem_parityHyperplane hd hq
  have hpNew : (fun i : Fin d ↦ if i.val = d - 1 then ⟨1, hq⟩ else ⟨0, by omega⟩) ∉
      (parityHyperplane d q).erase
        (fun i : Fin d ↦ if i.val = 0 ∨ i.val = d - 1 then ⟨1, hq⟩ else ⟨0, by omega⟩) :=
    fun hm ↦ pNew_notMem_parityHyperplane hd hq (Finset.mem_of_mem_erase hm)
  have hpos : 1 ≤ #(parityHyperplane d q) := Finset.card_pos.mpr ⟨_, hpOld⟩
  rw [Finset.card_insert_of_notMem hpNew, Finset.card_erase_of_mem hpOld,
    Nat.sub_add_cancel hpos, card_parityHyperplane (by omega) (by omega)]

/-- For `2 ≤ d` and `2 ≤ q`, the induced subgraph of `uniformHammingGraph d q` on
`perturbedParityHyperplane d q` has exact VC-dimension `1`. -/
theorem vcDim_induce_perturbedParityHyperplane {d q : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q) :
    ((uniformHammingGraph d q).induce
      (perturbedParityHyperplane d q : Set (Fin d → Fin q))).vcDim = 1 := by
  let pNew : Fin d → Fin q := fun i ↦ if i.val = d - 1 then ⟨1, hq⟩ else ⟨0, by omega⟩
  let pOld : Fin d → Fin q :=
    fun i ↦ if i.val = 0 ∨ i.val = d - 1 then ⟨1, hq⟩ else ⟨0, by omega⟩
  let pZero : Fin d → Fin q := fun _ ↦ ⟨0, by omega⟩
  apply le_antisymm
  · refine vcDim_induce_le_one_of_star (uniformHammingGraph d q)
      (perturbedParityHyperplane d q) pNew fun u hu v hv hu_ne hv_ne ↦ ?_
    rw [mem_perturbedParityHyperplane] at hu hv
    simp only [hd, hq, and_self, ↓reduceDIte] at hu hv
    have huH : u ∈ parityHyperplane d q := (hu.resolve_left hu_ne).2
    have hvH : v ∈ parityHyperplane d q := (hv.resolve_left hv_ne).2
    exact not_adj_of_mem_parityHyperplane huH hvH
  · have hpNew_mem : pNew ∈ perturbedParityHyperplane d q := by
      rw [mem_perturbedParityHyperplane]
      simp only [hd, hq, and_self, ↓reduceDIte]
      exact Or.inl rfl
    have hpZero_ne : pZero ≠ pOld := fun hEq ↦ by
      have h0 := congrArg Fin.val (congrFun hEq ⟨0, by omega⟩)
      simp [pZero, pOld] at h0
    have hpZero_H : pZero ∈ parityHyperplane d q := by
      rw [mem_parityHyperplane]
      intro _
      simp [pZero]
    have hpZero_mem : pZero ∈ perturbedParityHyperplane d q := by
      rw [mem_perturbedParityHyperplane]
      simp only [hd, hq, and_self, ↓reduceDIte]
      exact Or.inr ⟨hpZero_ne, hpZero_H⟩
    have hadj : (uniformHammingGraph d q).Adj pZero pNew := by
      refine uniformHammingGraph_adj.mpr ⟨⟨d - 1, by omega⟩, ?_, fun j hj ↦ ?_⟩
      · simp [pZero, pNew]
      · have hjd : j.val ≠ d - 1 := fun hval ↦ hj (Fin.ext hval)
        simp [pZero, pNew, hjd]
    exact one_le_vcDim_induce_of_adj hpZero_mem hpNew_mem hadj

/-- Given natural numbers `d ≥ 2` and `q ≥ 2`, there exists a subset `U` of the vertices of
$H(d, q)$ of cardinality `q ^ (d - 1)` whose induced subgraph has VC-dimension `1`. -/
theorem exists_subset_card_pow_vcDim_eq_one {d q : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q) :
    ∃ U : Finset (Fin d → Fin q),
      #U = q ^ (d - 1) ∧
        ((uniformHammingGraph d q).induce (U : Set (Fin d → Fin q))).vcDim = 1 :=
  ⟨perturbedParityHyperplane d q, card_perturbedParityHyperplane hd hq,
    vcDim_induce_perturbedParityHyperplane hd hq⟩

end ParityHyperplane

/-! ### 4. Concrete Intended-Domain Witnesses on $H(3, 4)$ and $H(4, 3)$ -/

section ConcreteWitnesses

/-- Concrete intended-domain cardinality witness on $H(3, 4)$: `shiftedCubeBannerSet 4` has `20`
vertices (`5 * 4 ^ 2 / 4 = 20`). -/
theorem card_shiftedCubeBannerSet_four : #(shiftedCubeBannerSet 4) = 20 := by
  rw [card_shiftedCubeBannerSet (by decide : Even 4)]
  decide

/-- Concrete intended-domain VC-dimension witness on $H(3, 4)$: the induced subgraph on
`shiftedCubeBannerSet 4` has VC-dimension `1`. -/
theorem vcDim_induce_shiftedCubeBannerSet_four :
    ((uniformHammingGraph 3 4).induce (shiftedCubeBannerSet 4 : Set (Fin 3 → Fin 4))).vcDim = 1 :=
  vcDim_induce_shiftedCubeBannerSet (by decide : 2 ≤ 4)

/-- Positive benchmark check on $H(3, 4)$: the shifted second-layer point `(3, 1, 2)` belongs to
`shiftedCubeBannerSet 4`. -/
theorem mem_shiftedCubeBannerSet_four_shifted :
    (![3, 1, 2] : Fin 3 → Fin 4) ∈ shiftedCubeBannerSet 4 := by
  decide

/-- Negative benchmark check on $H(3, 4)$: the unshifted second-layer point `(0, 0, 2)` does not
belong to `shiftedCubeBannerSet 4`. -/
theorem notMem_shiftedCubeBannerSet_four_unshifted :
    (![0, 0, 2] : Fin 3 → Fin 4) ∉ shiftedCubeBannerSet 4 := by
  decide

/-- Concrete intended-domain witness on $H(4, 3)$: `parityHyperplane 4 3` has `27` vertices. -/
theorem card_parityHyperplane_four_three : #(parityHyperplane 4 3) = 27 := by
  rw [card_parityHyperplane (by decide) (by decide)]
  decide

/-- Concrete intended-domain witness on $H(4, 3)$: the unperturbed parity hyperplane
`parityHyperplane 4 3` has induced VC-dimension `0`. -/
theorem vcDim_induce_parityHyperplane_four_three :
    ((uniformHammingGraph 4 3).induce (parityHyperplane 4 3 : Set (Fin 4 → Fin 3))).vcDim = 0 :=
  vcDim_induce_parityHyperplane 4 3

/-- Concrete intended-domain witness on $H(4, 3)$: `perturbedParityHyperplane 4 3` has `27`
vertices (`3 ^ (4 - 1) = 27`). -/
theorem card_perturbedParityHyperplane_four_three : #(perturbedParityHyperplane 4 3) = 27 := by
  rw [card_perturbedParityHyperplane (by decide) (by decide)]
  decide

/-- Concrete intended-domain witness on $H(4, 3)$: `perturbedParityHyperplane 4 3` has induced
VC-dimension `1`. -/
theorem vcDim_induce_perturbedParityHyperplane_four_three :
    ((uniformHammingGraph 4 3).induce
      (perturbedParityHyperplane 4 3 : Set (Fin 4 → Fin 3))).vcDim = 1 :=
  vcDim_induce_perturbedParityHyperplane (by decide) (by decide)

end ConcreteWitnesses

end Papers.arxiv_2505_14641
