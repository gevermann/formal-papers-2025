module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Balázs Patkós, Zsolt Tuza,
   "Bipartite Turán number of trees", arXiv:2502.09052, https://arxiv.org/abs/2502.09052.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09052.Defs
public import Papers.arxiv_2502_09052.Constructions

import Papers.arxiv_2502_09052.Classes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite Turán Numbers for Bipartition-Size Tree Classes (Theorem 10)

This module formalizes Theorem 10 of Caro, Patkós, and Tuza
(`arXiv:2502.09052`), proved under standard Lean axioms:

1. **Part (1), Case-1 Erratum #3 disproof**: at $k = 2$, $\ell = 3 = 2k - 1$, and $a = b = 32$,
   $\mathrm{ex}_{\mathrm{b}}(32, 32, \mathcal{T}_{2,3}) \ge 64 \ne 62$.
2. **Part (1), $k = \ell = 1$ boundary case**:
   $\mathrm{ex}_{\mathrm{b}}(a, b, \mathcal{T}_{1,1}) = 0$, and the unique extremal subgraph is
   `twoCompleteBipartiteGraph 0 a b` (the empty graph).
3. **Part (1), sharp repair (`2 ≤ k`, `k ≤ l ≤ 2 * k - 2`, `4 * k ^ 3 ≤ a`, `a ≤ b`)**:
   $\mathrm{ex}_{\mathrm{b}}(a, b, \mathcal{T}_{k,\ell}) = (k - 1)(a + b - 2(k - 1))$, with
   unique extremal graph `twoCompleteBipartiteGraph (k - 1) a b`.
4. **Part (2), Case-1 Erratum #4 disproof**: at $k = 2$, $\ell = 4$, and $a = b = 6$,
   $\mathrm{ex}_{\mathrm{b}}(6, 6, \mathcal{T}_{2,4}) \le 18 \ne 36$.
5. **Part (2), sharp repair (`1 ≤ k`, `2 * k ≤ l`)**:
   $2 \cdot \mathrm{ex}_{\mathrm{b}}(a, b, \mathcal{T}_{k,\ell}) \le (\ell - 1)(a + b)$,
   sharp when $a = b = n$ and $(\ell - 1) \mid n$.

## Main declarations

Inside `namespace Papers.arxiv_2502_09052`:

- `not_bipartiteExtremalNumberFamily_bipartiteTreeClass_two_three_eq`:
  Case-1 disproof of Theorem 10 (1) at `(k, l, a, b) = (2, 3, 32, 32)`.
- `bipartiteExtremalNumberFamily_bipartiteTreeClass_one_one`,
  `extremal_bipartiteTreeClass_one_one_iso`:
  Theorem 10 (1) at `k = l = 1`.
- `bipartiteExtremalNumberFamily_bipartiteTreeClass_of_le_two_mul_sub_two`,
  `extremal_bipartiteTreeClass_of_le_two_mul_sub_two_iso`:
  Theorem 10 (1) sharp repair (`2 ≤ k`, `k ≤ l ≤ 2 * k - 2`, `4 * k ^ 3 ≤ a ≤ b`).
- `not_bipartiteExtremalNumberFamily_bipartiteTreeClass_two_four_eq`:
  Case-1 disproof of Theorem 10 (2) at `(k, l, a, b) = (2, 4, 6, 6)`.
- `two_mul_bipartiteExtremalNumberFamily_bipartiteTreeClass_le`,
  `bipartiteExtremalNumberFamily_bipartiteTreeClass_symm_eq_of_dvd`:
  Theorem 10 (2) sharp repair (`1 ≤ k`, `2 * k ≤ l`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.09052`), Section 1.3
(lines 433–447) and Section 2 (lines 691–693), Theorem 10.

## Formalization Notes

- **Erratum #3 (Theorem 10 (1), `main.tex` line 441)**: Theorem 10 (1) allows
  $\ell = 2k - 1$, where $16 K_{2,2}$ is $\mathcal{T}_{2,3}$-free inside $K_{32, 32}$ with
  $64 > 62$ edges (`not_bipartiteExtremalNumberFamily_bipartiteTreeClass_two_three_eq`).
  The sharp range is $k = \ell = 1$ or $2 \le k$ and $k \le \ell \le 2k - 2$.
- **Erratum #4 (Theorem 10 (2), `main.tex` line 444)**: Theorem 10 (2) omits the factor $1 / 2$
  from Theorem 9 (3) and asserts tightness at $(\ell - 1)(a + b)$ when $a = b = n$ and
  $(\ell - 1) \mid n$; at $(k, \ell, n) = (2, 4, 6)$ the true value is $18 \ne 36$
  (`not_bipartiteExtremalNumberFamily_bipartiteTreeClass_two_four_eq`).
-/

public section

open Finset Fintype SimpleGraph

namespace Papers.arxiv_2502_09052

/-! ### 1. Embedding Double Stars into `BipartiteTreeClass k l` -/

section DoubleStarMember

private def doubleStarBipartiteEquiv {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    Option (Fin (k - 1)) ⊕ Option (Fin (l - 1)) ≃ Fin k ⊕ Fin l where
  toFun
    | .inl none => .inr ⟨0, hl⟩
    | .inl (some i) => .inl ⟨i.1 + 1, by omega⟩
    | .inr none => .inl ⟨0, hk⟩
    | .inr (some j) => .inr ⟨j.1 + 1, by omega⟩
  invFun
    | .inl i => if h : i.1 = 0 then .inr none else .inl (some ⟨i.1 - 1, by omega⟩)
    | .inr j => if h : j.1 = 0 then .inl none else .inr (some ⟨j.1 - 1, by omega⟩)
  left_inv x := by
    rcases x with (_ | i) | (_ | j)
    · rfl
    · simp
    · rfl
    · simp
  right_inv x := by
    rcases x with i | j
    · by_cases hi : i.1 = 0
      · simp [hi, Fin.ext_iff]
      · simp only [hi, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff]; omega
    · by_cases hj : j.1 = 0
      · simp [hj, Fin.ext_iff]
      · simp only [hj, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]; omega

private def doubleStarBipartiteTree {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    BipartiteTreeClass k l :=
  let ψ := doubleStarBipartiteEquiv hk hl
  let F : SimpleGraph (Fin k ⊕ Fin l) := (doubleStar (k - 1) (l - 1)).map ψ.toEmbedding
  have hle : F ≤ completeBipartiteGraph (Fin k) (Fin l) := by
    intro u v hadj
    obtain ⟨_, a, b, hab, rfl, rfl⟩ := hadj
    rcases a with (_ | i) | (_ | j) <;> rcases b with (_ | i') | (_ | j') <;>
      simp [ψ, doubleStarBipartiteEquiv] at hab ⊢
  have htree : F.IsTree :=
    (Iso.map ψ (doubleStar (k - 1) (l - 1))).isTree_iff.mp (isTree_doubleStar (k - 1) (l - 1))
  ⟨F, hle, htree⟩

private lemma doubleStarBipartiteTree_iso {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    Nonempty (doubleStar (k - 1) (l - 1) ≃g (doubleStarBipartiteTree hk hl).1) :=
  ⟨Iso.map (doubleStarBipartiteEquiv hk hl) (doubleStar (k - 1) (l - 1))⟩

end DoubleStarMember

/-! ### 2. Theorem 10 (1): Disproof at `l = 2 * k - 1`, `k = l = 1` Case, and Sharp Repair -/

section Theorem10Part1

/-- **Case-1 Erratum #3 disproof of Theorem 10 (1)**: at `k = 2`,
`l = 3 = 2 * k - 1`, and `a = b = 32 = 4 * k ^ 3`, `blockCompleteBipartiteGraph 32 2` is
`T`-free for every `T ∈ BipartiteTreeClass 2 3` and has `64` edges, refuting
`(k - 1) * (a + b - 2 * (k - 1)) = 62`. -/
theorem not_bipartiteExtremalNumberFamily_bipartiteTreeClass_two_three_eq :
    bipartiteExtremalNumberFamily 32 32
        (Subtype.val : BipartiteTreeClass 2 3 → SimpleGraph (Fin 2 ⊕ Fin 3)) ≠
      (2 - 1) * (32 + 32 - 2 * (2 - 1)) := by
  have hfree : ∀ T : BipartiteTreeClass 2 3, T.1.Free (blockCompleteBipartiteGraph 32 2) :=
    fun T ↦ free_blockCompleteBipartiteGraph_of_part_gt (by decide) T.2.2.connected T.2.1
      (by decide)
  have hle := card_edgeFinset_le_bipartiteExtremalNumberFamily
    (Subtype.val : BipartiteTreeClass 2 3 → SimpleGraph (Fin 2 ⊕ Fin 3))
    (blockCompleteBipartiteGraph_le 32 2) hfree
  rw [card_edgeFinset_blockCompleteBipartiteGraph (by decide)] at hle
  omega

private lemma not_adj_of_bipartiteTreeClass_one_one_free {a b : ℕ}
    {G : SimpleGraph (Fin a ⊕ Fin b)}
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    (h_free : ∀ T : BipartiteTreeClass 1 1, T.1.Free G)
    (u v : Fin a ⊕ Fin b) : ¬ G.Adj u v := by
  intro hadj
  let T₀ := doubleStarBipartiteTree (le_refl 1) (le_refl 1)
  obtain ⟨e⟩ := doubleStarBipartiteTree_iso (le_refl 1) (le_refl 1)
  have hadj_side : ∃ (i : Fin a) (j : Fin b), G.Adj (.inl i) (.inr j) := by
    have hcb := h_le hadj
    rcases u with i | j <;> rcases v with i' | j'
    · simp at hcb
    · exact ⟨i, j', hadj⟩
    · exact ⟨i', j, hadj.symm⟩
    · simp at hcb
  obtain ⟨i, j, hij⟩ := hadj_side
  let f : Option (Fin 0) ⊕ Option (Fin 0) → Fin a ⊕ Fin b
    | .inl none => .inl i
    | .inl (some x) => x.elim0
    | .inr none => .inr j
    | .inr (some y) => y.elim0
  have hfinj : Function.Injective f := by
    intro x y h
    rcases x with (_ | x) | (_ | y') <;> rcases y with (_ | x₂) | (_ | y₂) <;>
      first | exact x.elim0 | exact y'.elim0 | exact x₂.elim0 | exact y₂.elim0 |
        rfl | simp [f] at h
  have hhom : ∀ {x y : Option (Fin 0) ⊕ Option (Fin 0)},
      (doubleStar 0 0).Adj x y → G.Adj (f x) (f y) := by
    intro x y hxy
    rcases x with (_ | x) | (_ | y') <;> rcases y with (_ | x₂) | (_ | y₂) <;>
      first | exact x.elim0 | exact y'.elim0 | exact x₂.elim0 | exact y₂.elim0 |
        exact hij | exact hij.symm | simp at hxy
  exact h_free T₀ ⟨(⟨⟨f, hhom⟩, hfinj⟩ : (doubleStar 0 0).Copy G).comp e.symm.toCopy⟩

/-- **Theorem 10 (1), `k = l = 1` boundary case**:
`ex_b(a, b, BipartiteTreeClass 1 1) = 0`. -/
theorem bipartiteExtremalNumberFamily_bipartiteTreeClass_one_one (a b : ℕ) :
    bipartiteExtremalNumberFamily a b
        (Subtype.val : BipartiteTreeClass 1 1 → SimpleGraph (Fin 1 ⊕ Fin 1)) = 0 := by
  refine Nat.eq_zero_of_le_zero ((bipartiteExtremalNumberFamily_le_iff _ _ _ _).mpr ?_)
  intro G _ h_le h_free
  have hbot : G = ⊥ := by
    ext u v
    exact iff_of_false (not_adj_of_bipartiteTreeClass_one_one_free h_le h_free u v) id
  subst hbot
  simp

/-- **Theorem 10 (1), `k = l = 1` extremal uniqueness**: any
`BipartiteTreeClass 1 1`-free spanning subgraph of `completeBipartiteGraph (Fin a) (Fin b)` is
isomorphic to `twoCompleteBipartiteGraph 0 a b` (the empty graph). -/
theorem extremal_bipartiteTreeClass_one_one_iso {a b : ℕ}
    {G : SimpleGraph (Fin a ⊕ Fin b)}
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    (h_free : ∀ T : BipartiteTreeClass 1 1, T.1.Free G) :
    Nonempty (G ≃g twoCompleteBipartiteGraph 0 a b) := by
  refine ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  refine iff_of_false ?_ (not_adj_of_bipartiteTreeClass_one_one_free h_le h_free u v)
  rcases u with i | j <;> rcases v with i' | j' <;> simp

/-- **Theorem 10 (1), sharp repair**: for `2 ≤ k`, `k ≤ l ≤ 2 * k - 2`,
and `4 * k ^ 3 ≤ a ≤ b`,
`ex_b(a, b, BipartiteTreeClass k l) = (k - 1) * (a + b - 2 * (k - 1))`. -/
theorem bipartiteExtremalNumberFamily_bipartiteTreeClass_of_le_two_mul_sub_two
    {k l a b : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l) (hl : l ≤ 2 * k - 2)
    (ha : 4 * k ^ 3 ≤ a) (hab : a ≤ b) :
    bipartiteExtremalNumberFamily a b
        (Subtype.val : BipartiteTreeClass k l → SimpleGraph (Fin k ⊕ Fin l)) =
      (k - 1) * (a + b - 2 * (k - 1)) := by
  let T₀ := doubleStarBipartiteTree (by omega : 1 ≤ k) (by omega : 1 ≤ l)
  obtain ⟨e⟩ := doubleStarBipartiteTree_iso (by omega : 1 ≤ k) (by omega : 1 ≤ l)
  have hka : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
  have ha' : 4 * (k - 1 + 1) ^ 3 ≤ a := by rwa [hka]
  have hb' : 4 * (k - 1 + 1) ^ 3 ≤ b := ha'.trans hab
  have hpow : k ≤ 4 * k ^ 3 := by
    have hk2 : k ≤ k * k := by nlinarith
    rw [pow_three]
    nlinarith
  have hsa : k - 1 ≤ a := by omega
  have hsb : k - 1 ≤ b := by omega
  refine le_antisymm ?_ ?_
  · have hmem := bipartiteExtremalNumberFamily_le_of_mem
      (Subtype.val : BipartiteTreeClass k l → SimpleGraph (Fin k ⊕ Fin l)) a b T₀
    rw [bipartiteExtremalNumber_congr rfl rfl e.symm,
      bipartiteExtremalNumber_doubleStar_of_lt_two_mul (by omega) (by omega) ha' hb'] at hmem
    exact hmem
  · have hfree : ∀ T : BipartiteTreeClass k l,
        T.1.Free (twoCompleteBipartiteGraph (k - 1) a b) := fun T ↦
      free_twoCompleteBipartiteGraph_of_part_gt T.2.2.connected T.2.1 (by omega) (by omega)
    have hle := card_edgeFinset_le_bipartiteExtremalNumberFamily
      (Subtype.val : BipartiteTreeClass k l → SimpleGraph (Fin k ⊕ Fin l))
      (twoCompleteBipartiteGraph_le (k - 1) a b) hfree
    rw [card_edgeFinset_twoCompleteBipartiteGraph hsa hsb] at hle
    rwa [show a - (k - 1) + (b - (k - 1)) = a + b - 2 * (k - 1) by omega] at hle

/-- **Theorem 10 (1), uniqueness**: for `2 ≤ k`, `k ≤ l ≤ 2 * k - 2`,
and `4 * k ^ 3 ≤ a ≤ b`, any `BipartiteTreeClass k l`-free spanning subgraph of
`completeBipartiteGraph (Fin a) (Fin b)` with `(k - 1) * (a + b - 2 * (k - 1))` edges is
isomorphic to `twoCompleteBipartiteGraph (k - 1) a b`. -/
theorem extremal_bipartiteTreeClass_of_le_two_mul_sub_two_iso
    {k l a b : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l) (hl : l ≤ 2 * k - 2)
    (ha : 4 * k ^ 3 ≤ a) (hab : a ≤ b)
    {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    (h_free : ∀ T : BipartiteTreeClass k l, T.1.Free G)
    (hedges : #G.edgeFinset = (k - 1) * (a + b - 2 * (k - 1))) :
    Nonempty (G ≃g twoCompleteBipartiteGraph (k - 1) a b) := by
  let T₀ := doubleStarBipartiteTree (by omega : 1 ≤ k) (by omega : 1 ≤ l)
  obtain ⟨e⟩ := doubleStarBipartiteTree_iso (by omega : 1 ≤ k) (by omega : 1 ≤ l)
  have hka : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
  have ha' : 4 * (k - 1 + 1) ^ 3 ≤ a := by rwa [hka]
  have hb' : 4 * (k - 1 + 1) ^ 3 ≤ b := ha'.trans hab
  have hfree_ds : (doubleStar (k - 1) (l - 1)).Free G :=
    (free_congr e (.refl (G := G))).mpr (h_free T₀)
  exact extremal_doubleStar_of_lt_two_mul_iso (by omega) (by omega) ha' hb' h_le hfree_ds hedges

end Theorem10Part1

/-! ### 3. Theorem 10 (2): Disproof of Missing Factor `1 / 2` and Sharp Repair (`2 * k ≤ l`) -/

section Theorem10Part2

/-- **Theorem 10 (2), sharp repair**: for `1 ≤ k` and `2 * k ≤ l`,
`2 * ex_b(a, b, BipartiteTreeClass k l) ≤ (l - 1) * (a + b)`. -/
theorem two_mul_bipartiteExtremalNumberFamily_bipartiteTreeClass_le
    {k l a b : ℕ} (hk : 1 ≤ k) (hl : 2 * k ≤ l) :
    2 * bipartiteExtremalNumberFamily a b
        (Subtype.val : BipartiteTreeClass k l → SimpleGraph (Fin k ⊕ Fin l)) ≤
      (l - 1) * (a + b) := by
  let T₀ := doubleStarBipartiteTree hk (by omega : 1 ≤ l)
  obtain ⟨e⟩ := doubleStarBipartiteTree_iso hk (by omega : 1 ≤ l)
  have hmem := bipartiteExtremalNumberFamily_le_of_mem
    (Subtype.val : BipartiteTreeClass k l → SimpleGraph (Fin k ⊕ Fin l)) a b T₀
  rw [bipartiteExtremalNumber_congr rfl rfl e.symm] at hmem
  have hup := two_mul_bipartiteExtremalNumber_doubleStar_le (s := k - 1) (t := l - 1)
    (a := a) (b := b) (by omega) (by omega)
  omega

/-- **Case-1 Erratum #4 disproof of Theorem 10 (2)**: at `k = 2`,
`l = 4`, and `a = b = 6`, `ex_b(6, 6, BipartiteTreeClass 2 4) ≤ 18 ≠ (4 - 1) * (6 + 6) = 36`. -/
theorem not_bipartiteExtremalNumberFamily_bipartiteTreeClass_two_four_eq :
    bipartiteExtremalNumberFamily 6 6
        (Subtype.val : BipartiteTreeClass 2 4 → SimpleGraph (Fin 2 ⊕ Fin 4)) ≠
      (4 - 1) * (6 + 6) := by
  have hup := two_mul_bipartiteExtremalNumberFamily_bipartiteTreeClass_le
    (k := 2) (l := 4) (a := 6) (b := 6) (by decide) (by decide)
  omega

/-- **Theorem 10 (2), equality**: for `1 ≤ k`, `2 * k ≤ l`, and
`l - 1 ∣ n`, `ex_b(n, n, BipartiteTreeClass k l) = (l - 1) * n`. -/
theorem bipartiteExtremalNumberFamily_bipartiteTreeClass_symm_eq_of_dvd
    {k l n : ℕ} (hk : 1 ≤ k) (hl : 2 * k ≤ l) (hdvd : l - 1 ∣ n) :
    bipartiteExtremalNumberFamily n n
        (Subtype.val : BipartiteTreeClass k l → SimpleGraph (Fin k ⊕ Fin l)) =
      (l - 1) * n := by
  refine le_antisymm ?_ ?_
  · have hup := two_mul_bipartiteExtremalNumberFamily_bipartiteTreeClass_le
      (k := k) (l := l) (a := n) (b := n) hk hl
    have harith : (l - 1) * (n + n) = 2 * ((l - 1) * n) := by ring
    omega
  · have hfree : ∀ T : BipartiteTreeClass k l,
        T.1.Free (blockCompleteBipartiteGraph n (l - 1)) := fun T ↦
      free_blockCompleteBipartiteGraph_of_part_gt (by omega) T.2.2.connected T.2.1
        (le_trans (by omega) (le_max_right k l))
    have hle := card_edgeFinset_le_bipartiteExtremalNumberFamily
      (Subtype.val : BipartiteTreeClass k l → SimpleGraph (Fin k ⊕ Fin l))
      (blockCompleteBipartiteGraph_le n (l - 1)) hfree
    rw [card_edgeFinset_blockCompleteBipartiteGraph (by omega)] at hle
    have hmul : (n / (l - 1)) * (l - 1) ^ 2 + (n % (l - 1)) ^ 2 = (l - 1) * n := by
      rw [Nat.mod_eq_zero_of_dvd hdvd]
      calc (n / (l - 1)) * (l - 1) ^ 2 + 0 ^ 2
          = ((n / (l - 1)) * (l - 1)) * (l - 1) := by ring
        _ = n * (l - 1) := by rw [Nat.div_mul_cancel hdvd]
        _ = (l - 1) * n := Nat.mul_comm n (l - 1)
    rwa [hmul] at hle

end Theorem10Part2

end Papers.arxiv_2502_09052
