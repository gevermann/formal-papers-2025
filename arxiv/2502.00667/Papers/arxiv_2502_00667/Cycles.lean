module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun-ichi Maezawa, Akira Saito, "Preorder
   induced by rainbow forbidden subgraphs", arXiv:2502.00667, https://arxiv.org/abs/2502.00667,
   DOI: https://doi.org/10.1016/j.disc.2025.114817. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_00667/README.md.
-/

public import Papers.arxiv_2502_00667.Domain

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cycle-vs-Cycle and Path-vs-Cycle Comparisons in the Rainbow-Forbidden Preorder

Formalizes Section 4.1 ("Cycle vs Cycle") and the path-vs-cycle part of Section 4.2 ("Tree vs
Cycle") of `arXiv:2502.00667`:
- Theorem `\label{Z1}` (`isRainbowFree_cycleGraph_of_isRainbowFree_Z1Graph`,
  `rainbowPreorder_Z1Graph_cycleGraph`): for every $k \ge 4$, $Z_1 \le C_k$ (proved at the
  host-graph level: every rainbow $Z_1$-free edge-colored complete graph is rainbow $C_k$-free);
- Corollary `\label{C3Ck}` (`cycleGraph_three_isContained_Z1Graph`,
  `rainbowPreorder_cycleGraph_three_cycleGraph`): for every $k \ge 3$, $C_3 \le C_k$;
- Theorem `\label{cycles}` (`rainbowPreorder_cycleGraph_mul_sub_two_add_two`,
  `rainbowPreorder_cycleGraph_four_even`): for every $k \ge 3$ and $t \ge 1$,
  $C_k \le C_{t(k-2)+2}$, and in particular $C_4 \le C_{2t}$ for $t \ge 2$;
- Theorem `\label{C4Ck}` (`not_rainbowPreorder_cycleGraph_four_odd`): for every odd integer $k$,
  $C_4 \not\le C_k$;
- Path-vs-cycle comparisons (`pathGraph_isContained_cycleGraph`,
  `rainbowPreorder_pathGraph_cycleGraph_of_le`,
  `not_rainbowPreorder_pathGraph_cycleGraph_sub_two` for Theorem `\label{Pk_Ck-2}`, and
  `rainbowPreorder_pathGraph_six_cycleGraph_five` for Theorem `\label{P6C5}`: $P_6 \le C_5$).

## Main declarations

- `Papers.arxiv_2502_00667.isRainbowFree_cycleGraph_of_isRainbowFree_Z1Graph`,
  `Papers.arxiv_2502_00667.rainbowPreorder_Z1Graph_cycleGraph`
- `Papers.arxiv_2502_00667.cycleGraph_three_isContained_Z1Graph`,
  `Papers.arxiv_2502_00667.rainbowPreorder_cycleGraph_three_cycleGraph`
- `Papers.arxiv_2502_00667.rainbowPreorder_cycleGraph_mul_sub_two_add_two`,
  `Papers.arxiv_2502_00667.rainbowPreorder_cycleGraph_four_even`
- `Papers.arxiv_2502_00667.not_rainbowPreorder_cycleGraph_four_odd`
- `Papers.arxiv_2502_00667.pathGraph_isContained_cycleGraph`,
  `Papers.arxiv_2502_00667.rainbowPreorder_pathGraph_cycleGraph_of_le`,
  `Papers.arxiv_2502_00667.not_rainbowPreorder_pathGraph_cycleGraph_sub_two`,
  `Papers.arxiv_2502_00667.rainbowPreorder_pathGraph_six_cycleGraph_five`

## Source correspondence

Corresponds to `rainbow_forbidden_for_arXiv.tex`, Sections 4.1–4.2
(lines 880–1227): Theorem `\label{Z1}` (L901–949), Corollary `\label{C3Ck}` (L953–956),
Theorem `\label{cycles}` (L960–991), Theorem `\label{C4Ck}` (L996–1062),
Theorem `\label{Pk_Ck-2}` (L1095–1127), and Theorem `\label{P6C5}` (L1136–1226).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2502_00667

open SimpleGraph

/-! ### 0. File-Local Rainbow Characterization Helpers for `Z1Graph`, `cycleGraph`, `pathGraph` -/

private lemma get_symm_top {V K : Type*} (C : TopEdgeLabeling V K) {u v : V}
    (h₁ : u ≠ v) (h₂ : v ≠ u) : C.get u v h₁ = C.get v u h₂ :=
  congrArg C (Subtype.ext Sym2.eq_swap)

private lemma get_congr_top {V K : Type*} (C : TopEdgeLabeling V K)
    {u₁ v₁ u₂ v₂ : V} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) (hu : u₁ = u₂) (hv : v₁ = v₂) :
    C.get u₁ v₁ h₁ = C.get u₂ v₂ h₂ := by
  subst hu; subst hv; rfl

private lemma get_congr_swap_top {V K : Type*} (C : TopEdgeLabeling V K)
    {u₁ v₁ u₂ v₂ : V} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) (hu : u₁ = v₂) (hv : v₁ = u₂) :
    C.get u₁ v₁ h₁ = C.get u₂ v₂ h₂ := by
  subst hu; subst hv; exact congrArg C (Subtype.ext Sym2.eq_swap)

private def cycSucc {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (by have := i.isLt; omega)⟩

private lemma cycSucc_val_of_lt {n : ℕ} {i : Fin n} (hi : i.val + 1 < n) :
    (cycSucc i).val = i.val + 1 :=
  Nat.mod_eq_of_lt hi

private lemma cycSucc_val_of_eq {n : ℕ} {i : Fin n} (hi : i.val = n - 1) :
    (cycSucc i).val = 0 := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  change (i.val + 1) % n = 0
  have hsum : i.val + 1 = n := by omega
  rw [hsum, Nat.mod_self]

private lemma cycSucc_eq_add_one {n : ℕ} [NeZero n] (i : Fin n) : cycSucc i = i + 1 := by
  apply Fin.ext
  have hpos : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  rcases eq_or_lt_of_le hpos with hn1 | hn2
  · have hn_eq : n = 1 := hn1.symm
    subst hn_eq
    simp [cycSucc]
  · rw [Fin.val_add]
    have h1 : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt hn2
    rw [h1]
    rfl

private lemma cycAdj {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : (cycleGraph n).Adj i (cycSucc i) := by
  have hnz : NeZero n := ⟨by omega⟩
  rw [cycSucc_eq_add_one]
  exact TauCeti.cycleGraph_adj_add_one hn i

private def cycleEdge {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : (cycleGraph n).edgeSet :=
  ⟨s(i, cycSucc i), cycAdj hn i⟩

private lemma cycleEdge_bijective {n : ℕ} (hn : 3 ≤ n) :
    Function.Bijective (cycleEdge hn) := by
  have hnz : NeZero n := ⟨by omega⟩
  refine ⟨fun i j hij ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · have hsym : s(i, cycSucc i) = s(j, cycSucc j) := congrArg Subtype.val hij
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have v1 : i.val = (cycSucc j).val := congrArg Fin.val h1
      have v2 : (cycSucc i).val = j.val := congrArg Fin.val h2
      by_cases hi : i.val + 1 < n <;> by_cases hj : j.val + 1 < n
      · rw [cycSucc_val_of_lt hj] at v1
        rw [cycSucc_val_of_lt hi] at v2
        omega
      · rw [cycSucc_val_of_eq (by omega)] at v1
        rw [cycSucc_val_of_lt hi] at v2
        omega
      · rw [cycSucc_val_of_lt hj] at v1
        rw [cycSucc_val_of_eq (by omega)] at v2
        omega
      · rw [cycSucc_val_of_eq (by omega)] at v1
        rw [cycSucc_val_of_eq (by omega)] at v2
        omega
  · induction s using Sym2.ind with | _ u v =>
    rcases @TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj n hnz u v hs with rfl | rfl
    · exact ⟨u, Subtype.ext (by dsimp [cycleEdge]; rw [cycSucc_eq_add_one])⟩
    · exact ⟨v, Subtype.ext (by dsimp [cycleEdge]; rw [cycSucc_eq_add_one]; exact Sym2.eq_swap)⟩

private lemma isRainbowCopy_cycleGraph_iff {V K : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling K) {n : ℕ} (hn : 3 ≤ n) (f : Copy (cycleGraph n) G) :
    C.IsRainbowGraphCopy f ↔ Function.Injective (fun i : Fin n ↦
      C.get (f i) (f (cycSucc i)) (f.toHom.map_adj (cycAdj hn i))) := by
  rw [EdgeLabeling.isRainbowGraphCopy_iff]
  have hbij := cycleEdge_bijective hn
  have hcomp : (C.pullback f.toHom) ∘ (cycleEdge hn) =
      fun i : Fin n ↦ C.get (f i) (f (cycSucc i)) (f.toHom.map_adj (cycAdj hn i)) := rfl
  rw [← hcomp]
  exact ⟨fun hg ↦ hg.comp hbij.injective, fun hge e₁ e₂ heq ↦ by
    obtain ⟨i₁, rfl⟩ := hbij.surjective e₁
    obtain ⟨i₂, rfl⟩ := hbij.surjective e₂
    exact congrArg (cycleEdge hn) (hge heq)⟩

private def pathEdge (n : ℕ) (i : Fin (n - 1)) : (pathGraph n).edgeSet :=
  ⟨s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), by simp [pathGraph_adj]⟩

private lemma pathEdge_bijective (n : ℕ) : Function.Bijective (pathEdge n) := by
  refine ⟨fun i j hij ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · have hsym : s((⟨i.val, by omega⟩ : Fin n), ⟨i.val + 1, by omega⟩) =
        s(⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩) := congrArg Subtype.val hij
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (Fin.mk.inj h1)
    · have v1 : i.val = j.val + 1 := Fin.mk.inj h1
      have v2 : i.val + 1 = j.val := Fin.mk.inj h2
      omega
  · induction s using Sym2.ind with | _ u v =>
    rw [mem_edgeSet, pathGraph_adj] at hs
    rcases hs with huv | hvu
    · refine ⟨⟨u.val, by omega⟩, Subtype.ext ?_⟩
      dsimp [pathEdge]
      rw [Sym2.eq_iff]
      exact Or.inl ⟨rfl, Fin.ext huv⟩
    · refine ⟨⟨v.val, by omega⟩, Subtype.ext ?_⟩
      dsimp [pathEdge]
      rw [Sym2.eq_iff]
      exact Or.inr ⟨rfl, Fin.ext hvu⟩

private lemma isRainbowCopy_pathGraph_iff {V K : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling K) {n : ℕ} (f : Copy (pathGraph n) G) :
    C.IsRainbowGraphCopy f ↔ Function.Injective (fun i : Fin (n - 1) ↦
      C.get (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩)
        (f.toHom.map_adj (by simp [pathGraph_adj]))) := by
  rw [EdgeLabeling.isRainbowGraphCopy_iff]
  have hbij := pathEdge_bijective n
  have hcomp : (C.pullback f.toHom) ∘ (pathEdge n) =
      fun i : Fin (n - 1) ↦
        C.get (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩)
          (f.toHom.map_adj (by simp [pathGraph_adj])) := rfl
  rw [← hcomp]
  exact ⟨fun hg ↦ hg.comp hbij.injective, fun hge e₁ e₂ heq ↦ by
    obtain ⟨i₁, rfl⟩ := hbij.surjective e₁
    obtain ⟨i₂, rfl⟩ := hbij.surjective e₂
    exact congrArg (pathEdge n) (hge heq)⟩

private lemma z1_not_nodup {V K : Type*} {C : TopEdgeLabeling V K}
    (hZ : C.IsRainbowFree Z1Graph) {c a b d : V}
    (hca : c ≠ a) (hcb : c ≠ b) (hcd : c ≠ d) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ¬ [C.get c b hcb, C.get c a hca, C.get a b hab, C.get c d hcd].Nodup := by
  intro hnd
  let L : Fin 4 → K := ![C.get c b hcb, C.get c a hca, C.get a b hab, C.get c d hcd]
  have hL_inj : Function.Injective L := List.nodup_ofFn.mp hnd
  let g : Copy Z1Graph (⊤ : SimpleGraph V) :=
    copyZ1Graph (G := ⊤) hca hcb hcd hab had hbd hca hcb hcd hab
  refine hZ g ?_
  rw [EdgeLabeling.isRainbowGraphCopy_iff]
  let idx : Fin 4 → Z1Graph.edgeSet :=
    ![⟨s(0, 2), by decide⟩, ⟨s(0, 1), by decide⟩, ⟨s(1, 2), by decide⟩, ⟨s(0, 3), by decide⟩]
  have hsurj : Function.Surjective idx := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with | _ u v =>
    fin_cases u <;> fin_cases v <;>
      first
      | exact absurd hs (by decide)
      | exact ⟨0, Subtype.ext rfl⟩ | exact ⟨0, Subtype.ext Sym2.eq_swap⟩
      | exact ⟨1, Subtype.ext rfl⟩ | exact ⟨1, Subtype.ext Sym2.eq_swap⟩
      | exact ⟨2, Subtype.ext rfl⟩ | exact ⟨2, Subtype.ext Sym2.eq_swap⟩
      | exact ⟨3, Subtype.ext rfl⟩ | exact ⟨3, Subtype.ext Sym2.eq_swap⟩
  have hval : ∀ i : Fin 4, EdgeLabeling.pullback C g.toHom (idx i) = L i := fun i ↦ by
    fin_cases i
    · exact get_congr_top C _ hcb (copyZ1Graph_zero ..) (copyZ1Graph_two ..)
    · exact get_congr_top C _ hca (copyZ1Graph_zero ..) (copyZ1Graph_one ..)
    · exact get_congr_top C _ hab (copyZ1Graph_one ..) (copyZ1Graph_two ..)
    · exact get_congr_top C _ hcd (copyZ1Graph_zero ..) (copyZ1Graph_three ..)
  intro e₁ e₂ heq
  obtain ⟨i₁, rfl⟩ := hsurj e₁
  obtain ⟨i₂, rfl⟩ := hsurj e₂
  rw [hval i₁, hval i₂] at heq
  exact congrArg idx (hL_inj heq)

private lemma path6_not_nodup {V K : Type*} {C : TopEdgeLabeling V K}
    (hP : C.IsRainbowFree (pathGraph 6)) {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (hv : Function.Injective ![v₀, v₁, v₂, v₃, v₄, v₅])
    (h01 : v₀ ≠ v₁) (h12 : v₁ ≠ v₂) (h23 : v₂ ≠ v₃) (h34 : v₃ ≠ v₄) (h45 : v₄ ≠ v₅) :
    ¬ [C.get v₀ v₁ h01, C.get v₁ v₂ h12, C.get v₂ v₃ h23,
       C.get v₃ v₄ h34, C.get v₄ v₅ h45].Nodup := by
  intro hnd
  let L : Fin 5 → K :=
    ![C.get v₀ v₁ h01, C.get v₁ v₂ h12, C.get v₂ v₃ h23, C.get v₃ v₄ h34, C.get v₄ v₅ h45]
  have hL_inj : Function.Injective L := List.nodup_ofFn.mp hnd
  let g := copyPathTop ![v₀, v₁, v₂, v₃, v₄, v₅] hv
  refine hP g ((isRainbowCopy_pathGraph_iff C g).mpr ?_)
  have hval : ∀ i : Fin 5,
      C.get (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩)
        (g.toHom.map_adj (by simp [pathGraph_adj])) = L i := fun i ↦ by
    fin_cases i <;> exact get_congr_top C _ _ (copyPathTop_apply ..) (copyPathTop_apply ..)
  intro i j hij
  dsimp only at hij
  rw [hval i, hval j] at hij
  exact hL_inj hij

/-! ### 1. Section 4.1: Cycle vs Cycle (`Theorem \ref{Z1}`, `Corollary \ref{C3Ck}`,
`Theorem \ref{cycles}`, `Theorem \ref{C4Ck}`) -/

private lemma isRainbowFree_cycleGraph_four_of_Z1Graph {V K : Type*}
    (C : TopEdgeLabeling V K) (hZ : C.IsRainbowFree Z1Graph) :
    C.IsRainbowFree (cycleGraph 4) := by
  intro f hf
  have hinj := (isRainbowCopy_cycleGraph_iff C (by omega) f).mp hf
  let x : Fin 4 → V := f
  have hx : Function.Injective x := f.injective
  have h01 : x 0 ≠ x 1 := hx.ne (by decide)
  have h02 : x 0 ≠ x 2 := hx.ne (by decide)
  have h03 : x 0 ≠ x 3 := hx.ne (by decide)
  have h12 : x 1 ≠ x 2 := hx.ne (by decide)
  have h13 : x 1 ≠ x 3 := hx.ne (by decide)
  have h23 : x 2 ≠ x 3 := hx.ne (by decide)
  let c01 := C.get (x 0) (x 1) h01
  let c12 := C.get (x 1) (x 2) h12
  let c23 := C.get (x 2) (x 3) h23
  let c30 := C.get (x 3) (x 0) h03.symm
  let d := C.get (x 0) (x 2) h02
  have hc01_12 : c01 ≠ c12 := hinj.ne (by decide : (0 : Fin 4) ≠ 1)
  have hc01_23 : c01 ≠ c23 := hinj.ne (by decide : (0 : Fin 4) ≠ 2)
  have hc01_30 : c01 ≠ c30 := hinj.ne (by decide : (0 : Fin 4) ≠ 3)
  have hc12_23 : c12 ≠ c23 := hinj.ne (by decide : (1 : Fin 4) ≠ 2)
  have hc12_30 : c12 ≠ c30 := hinj.ne (by decide : (1 : Fin 4) ≠ 3)
  have hc23_30 : c23 ≠ c30 := hinj.ne (by decide : (2 : Fin 4) ≠ 3)
  -- Step 1: Z1 centered at x 0 with triangle x 0 - x 1 - x 2 and leaf x 3
  have hz1 : ¬ [d, c01, c12, c30].Nodup := by
    have h := z1_not_nodup hZ h01 h02 h03 h12 h13 h23
    rwa [get_symm_top C h03 h03.symm] at h
  have hd_mem1 : d = c01 ∨ d = c12 ∨ d = c30 := by
    by_contra hnot
    push Not at hnot
    exact hz1 (by
      simp [List.nodup_cons, hnot.1, hnot.2.1, hnot.2.2, hc01_12, hc01_30, hc12_30])
  -- Step 2: Z1 centered at x 2 with triangle x 2 - x 1 - x 0 and leaf x 3
  have hz2 : ¬ [d, c12, c01, c23].Nodup := by
    have h := z1_not_nodup hZ h12.symm h02.symm h23 h01.symm h13 h03
    rwa [get_symm_top C h02.symm h02, get_symm_top C h12.symm h12,
      get_symm_top C h01.symm h01] at h
  have hd_mem2 : d = c12 ∨ d = c01 ∨ d = c23 := by
    by_contra hnot
    push Not at hnot
    exact hz2 (by
      simp [List.nodup_cons, hnot.1, hnot.2.1, hnot.2.2, hc01_12.symm, hc12_23, hc01_23])
  have hd_cases : d = c01 ∨ d = c12 := by
    rcases hd_mem1 with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · rcases hd_mem2 with h2 | h2 | h2
      · exact absurd (h1.symm.trans h2).symm hc12_30
      · exact absurd (h1.symm.trans h2).symm hc01_30
      · exact absurd (h1.symm.trans h2).symm hc23_30
  rcases hd_cases with hd | hd
  · -- d = c01: Z1 centered at x 2 with triangle x 2 - x 3 - x 0 and leaf x 1 is rainbow
    have hz3 := z1_not_nodup hZ h23 h02.symm h12.symm h03.symm h13.symm h01
    rw [get_symm_top C h02.symm h02, get_symm_top C h12.symm h12] at hz3
    change ¬ [d, c23, c30, c12].Nodup at hz3
    rw [hd] at hz3
    exact hz3 (by
      simp [List.nodup_cons, hc01_23, hc01_30, hc01_12, hc23_30, hc12_23.symm, hc12_30.symm])
  · -- d = c12: Z1 centered at x 0 with triangle x 0 - x 3 - x 2 and leaf x 1 is rainbow
    have hz4 := z1_not_nodup hZ h03 h02 h01 h23.symm h13.symm h12.symm
    rw [get_symm_top C h03 h03.symm, get_symm_top C h23.symm h23] at hz4
    change ¬ [d, c30, c23, c01].Nodup at hz4
    rw [hd] at hz4
    exact hz4 (by
      simp [List.nodup_cons, hc12_30, hc12_23, hc01_12.symm, hc23_30.symm, hc01_30.symm,
        hc01_23.symm])

/-- For every $k \ge 4$, every rainbow $Z_1$-free edge-colored complete graph is rainbow
$C_k$-free. -/
theorem isRainbowFree_cycleGraph_of_isRainbowFree_Z1Graph {V K : Type*}
    (C : TopEdgeLabeling V K) {k : ℕ} (hk : 4 ≤ k) (hZ : C.IsRainbowFree Z1Graph) :
    C.IsRainbowFree (cycleGraph k) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 4 := ⟨k - 4, by omega⟩
  clear hk
  induction r with
  | zero => exact isRainbowFree_cycleGraph_four_of_Z1Graph C hZ
  | succ s ih =>
    set m := s + 4
    have hm : 4 ≤ m := by omega
    change C.IsRainbowFree (cycleGraph (m + 1))
    intro f hf
    have hc_inj := (isRainbowCopy_cycleGraph_iff C (by omega) f).mp hf
    let c : Fin (m + 1) → K := fun i ↦
      C.get (f i) (f (cycSucc i)) (f.toHom.map_adj (cycAdj (by omega) i))
    let i0 : Fin (m + 1) := ⟨0, by omega⟩
    let i1 : Fin (m + 1) := ⟨1, by omega⟩
    let im2 : Fin (m + 1) := ⟨m - 2, by omega⟩
    let im1 : Fin (m + 1) := ⟨m - 1, by omega⟩
    let im : Fin (m + 1) := ⟨m, by omega⟩
    have hi0_s : cycSucc i0 = i1 :=
      Fin.ext (cycSucc_val_of_lt (n := m + 1) (i := i0) (by change 0 + 1 < m + 1; omega))
    have him2_s : cycSucc im2 = im1 := Fin.ext (by
      rw [cycSucc_val_of_lt (n := m + 1) (i := im2) (by change m - 2 + 1 < m + 1; omega)]
      change m - 2 + 1 = m - 1; omega)
    have him1_s : cycSucc im1 = im := Fin.ext (by
      rw [cycSucc_val_of_lt (n := m + 1) (i := im1) (by change m - 1 + 1 < m + 1; omega)]
      change m - 1 + 1 = m; omega)
    have him_s : cycSucc im = i0 :=
      Fin.ext (cycSucc_val_of_eq (n := m + 1) (i := im) (by rfl))
    have hne_0_m : f i0 ≠ f im := f.injective.ne (fun h ↦ by
      have hv := congrArg Fin.val h; change 0 = m at hv; omega)
    have hne_0_m1 : f i0 ≠ f im1 := f.injective.ne (fun h ↦ by
      have hv := congrArg Fin.val h; change 0 = m - 1 at hv; omega)
    have hne_0_1 : f i0 ≠ f i1 := f.injective.ne (fun h ↦ by
      have hv := congrArg Fin.val h; change 0 = 1 at hv; omega)
    have hne_m_m1 : f im ≠ f im1 := f.injective.ne (fun h ↦ by
      have hv := congrArg Fin.val h; change m = m - 1 at hv; omega)
    have hne_m_1 : f im ≠ f i1 := f.injective.ne (fun h ↦ by
      have hv := congrArg Fin.val h; change m = 1 at hv; omega)
    have hne_m1_1 : f im1 ≠ f i1 := f.injective.ne (fun h ↦ by
      have hv := congrArg Fin.val h; change m - 1 = 1 at hv; omega)
    have hne_m1_m2 : f im1 ≠ f im2 := f.injective.ne (fun h ↦ by
      have hv := congrArg Fin.val h; change m - 1 = m - 2 at hv; omega)
    have hne_m_m2 : f im ≠ f im2 := f.injective.ne (fun h ↦ by
      have hv := congrArg Fin.val h; change m = m - 2 at hv; omega)
    have hne_0_m2 : f i0 ≠ f im2 := f.injective.ne (fun h ↦ by
      have hv := congrArg Fin.val h; change 0 = m - 2 at hv; omega)
    let chord := C.get (f i0) (f im1) hne_0_m1
    have hget_0_1 : C.get (f i0) (f i1) hne_0_1 = c i0 :=
      get_congr_top C _ _ rfl (congrArg f hi0_s.symm)
    have hget_m2_m1 : C.get (f im2) (f im1) hne_m1_m2.symm = c im2 :=
      get_congr_top C _ _ rfl (congrArg f him2_s.symm)
    have hget_m1_m : C.get (f im1) (f im) hne_m_m1.symm = c im1 :=
      get_congr_top C _ _ rfl (congrArg f him1_s.symm)
    have hget_m_0 : C.get (f im) (f i0) hne_0_m.symm = c im :=
      get_congr_top C _ _ rfl (congrArg f him_s.symm)
    -- Z1 at f i0 with triangle f i0 - f im - f im1 and leaf f i1
    have hz1 : ¬ [chord, c im, c im1, c i0].Nodup := by
      have h := z1_not_nodup hZ hne_0_m hne_0_m1 hne_0_1 hne_m_m1 hne_m_1 hne_m1_1
      rwa [get_symm_top C hne_0_m hne_0_m.symm, get_symm_top C hne_m_m1 hne_m_m1.symm,
        hget_m_0, hget_m1_m, hget_0_1] at h
    have hc_m_m1 : c im ≠ c im1 := hc_inj.ne (fun h ↦ by
      have hv := congrArg Fin.val h; change m = m - 1 at hv; omega)
    have hc_m_0 : c im ≠ c i0 := hc_inj.ne (fun h ↦ by
      have hv := congrArg Fin.val h; change m = 0 at hv; omega)
    have hc_m1_0 : c im1 ≠ c i0 := hc_inj.ne (fun h ↦ by
      have hv := congrArg Fin.val h; change m - 1 = 0 at hv; omega)
    have hch1 : chord = c im ∨ chord = c im1 ∨ chord = c i0 := by
      by_contra hnot
      push Not at hnot
      exact hz1 (by
        simp [List.nodup_cons, hnot.1, hnot.2.1, hnot.2.2, hc_m_m1, hc_m_0, hc_m1_0])
    -- Z1 at f im1 with triangle f im1 - f im - f i0 and leaf f im2
    have hz2 : ¬ [chord, c im1, c im, c im2].Nodup := by
      have h := z1_not_nodup hZ hne_m_m1.symm hne_0_m1.symm hne_m1_m2 hne_0_m.symm
        hne_m_m2 hne_0_m2
      rwa [get_symm_top C hne_0_m1.symm hne_0_m1, get_symm_top C hne_m1_m2 hne_m1_m2.symm,
        hget_m1_m, hget_m_0, hget_m2_m1] at h
    have hc_m1_m2 : c im1 ≠ c im2 := hc_inj.ne (fun h ↦ by
      have hv := congrArg Fin.val h; change m - 1 = m - 2 at hv; omega)
    have hc_m_m2 : c im ≠ c im2 := hc_inj.ne (fun h ↦ by
      have hv := congrArg Fin.val h; change m = m - 2 at hv; omega)
    have hc_0_m2 : c i0 ≠ c im2 := hc_inj.ne (fun h ↦ by
      have hv := congrArg Fin.val h; change 0 = m - 2 at hv; omega)
    have hch2 : chord = c im1 ∨ chord = c im ∨ chord = c im2 := by
      by_contra hnot
      push Not at hnot
      exact hz2 (by
        simp [List.nodup_cons, hnot.1, hnot.2.1, hnot.2.2, hc_m_m1.symm, hc_m1_m2, hc_m_m2])
    have hchord : chord = c im1 ∨ chord = c im := by
      rcases hch1 with h1 | h1 | h1
      · exact Or.inr h1
      · exact Or.inl h1
      · rcases hch2 with h2 | h2 | h2
        · exact absurd (h1.symm.trans h2).symm hc_m1_0
        · exact absurd (h1.symm.trans h2).symm hc_m_0
        · exact absurd (h1.symm.trans h2) hc_0_m2
    -- Contract to a rainbow copy of cycleGraph m on f 0, ..., f (m - 1)
    let gFun : Fin m → V := fun i ↦ f ⟨i.val, by omega⟩
    have hg_inj : Function.Injective gFun := fun i j hij ↦
      Fin.ext (Fin.mk.inj (f.injective hij))
    let g := copyCycleTop gFun hg_inj
    refine ih g ((isRainbowCopy_cycleGraph_iff C (by omega) g).mpr ?_)
    have hcol_g : ∀ i : Fin m,
        C.get (g i) (g (cycSucc i)) (g.toHom.map_adj (cycAdj (by omega) i)) =
          if i.val < m - 1 then c ⟨i.val, by omega⟩ else chord := fun i ↦ by
      by_cases hi : i.val < m - 1
      · simp only [hi, ↓reduceIte]
        have hi1 : (cycSucc i).val = i.val + 1 := cycSucc_val_of_lt (by omega)
        have hstep : (⟨(cycSucc i).val, by omega⟩ : Fin (m + 1)) =
            cycSucc (⟨i.val, by omega⟩ : Fin (m + 1)) := by
          apply Fin.ext
          rw [cycSucc_val_of_lt (n := m + 1) (i := ⟨i.val, by omega⟩)
            (by change i.val + 1 < m + 1; omega)]
          exact hi1
        exact get_congr_top C _ _ (copyCycleTop_apply ..)
          ((copyCycleTop_apply ..).trans (congrArg f hstep))
      · have hi_eq : i.val = m - 1 := by omega
        simp only [hi, ↓reduceIte]
        have hi1 : (cycSucc i).val = 0 := cycSucc_val_of_eq hi_eq
        have hgi : g i = f im1 :=
          (copyCycleTop_apply ..).trans (congrArg f (Fin.ext hi_eq))
        have hgi1 : g (cycSucc i) = f i0 :=
          (copyCycleTop_apply ..).trans (congrArg f (Fin.ext hi1))
        exact get_congr_swap_top C _ hne_0_m1 hgi hgi1
    intro i j hij
    dsimp only at hij
    rw [hcol_g i, hcol_g j] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (Fin.mk.inj (hc_inj hij))
    · exfalso
      rcases hchord with hch | hch <;> rw [hch] at hij
      · have hv := congrArg Fin.val (hc_inj hij)
        change i.val = m - 1 at hv; omega
      · have hv := congrArg Fin.val (hc_inj hij)
        change i.val = m at hv; omega
    · exfalso
      rcases hchord with hch | hch <;> rw [hch] at hij
      · have hv := congrArg Fin.val (hc_inj hij)
        change m - 1 = j.val at hv; omega
      · have hv := congrArg Fin.val (hc_inj hij)
        change m = j.val at hv; omega
    · exact Fin.ext (by omega)

/-- For every integer $k \ge 4$, $Z_1 \le C_k$ in the rainbow-forbidden preorder. -/
theorem rainbowPreorder_Z1Graph_cycleGraph {k : ℕ} (hk : 4 ≤ k) :
    RainbowPreorder Z1Graph (cycleGraph k) :=
  ⟨1, Nat.one_pos, fun _ _ C _ hZ ↦ isRainbowFree_cycleGraph_of_isRainbowFree_Z1Graph C hk hZ⟩

/-- `cycleGraph 3` embeds as a subgraph of `Z1Graph` ($C_3 \subseteq Z_1$). -/
theorem cycleGraph_three_isContained_Z1Graph : cycleGraph 3 ⊑ Z1Graph := by
  refine ⟨⟨⟨Fin.castSucc, fun {u v} huv ↦ ?_⟩, Fin.castSucc_injective 3⟩⟩
  fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide

/-- For every integer $k \ge 3$, $C_3 \le C_k$ in the rainbow-forbidden preorder. -/
theorem rainbowPreorder_cycleGraph_three_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    RainbowPreorder (cycleGraph 3) (cycleGraph k) := by
  rcases eq_or_lt_of_le hk with rfl | hk4
  · exact RainbowPreorder.refl _
  · exact (RainbowPreorder.of_isContained cycleGraph_three_isContained_Z1Graph).trans
      (rainbowPreorder_Z1Graph_cycleGraph hk4)

private lemma isRainbowFree_cycleGraph_mul_sub_two_add_two {V K : Type*}
    (C : TopEdgeLabeling V K) {k t : ℕ} (hk : 3 ≤ k) (ht : 1 ≤ t)
    (hfree : C.IsRainbowFree (cycleGraph k)) :
    C.IsRainbowFree (cycleGraph (t * (k - 2) + 2)) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  clear ht
  induction s with
  | zero =>
    have heq : (0 + 1) * (k - 2) + 2 = k := by omega
    rwa [heq]
  | succ r ih =>
    set M := (r + 1) * (k - 2) + 2
    set N := (r + 2) * (k - 2) + 2
    have hM3 : 3 ≤ M := by
      have hpos : 1 ≤ (r + 1) * (k - 2) := Nat.mul_pos (by omega) (by omega)
      omega
    have hNM : N = M + (k - 2) := by dsimp [M, N]; ring
    have hN4 : 4 ≤ N := by omega
    change C.IsRainbowFree (cycleGraph N)
    intro f hf
    have hc_inj := (isRainbowCopy_cycleGraph_iff C (by omega) f).mp hf
    let c : Fin N → K := fun i ↦
      C.get (f i) (f (cycSucc i)) (f.toHom.map_adj (cycAdj (by omega) i))
    -- Construct D' : Copy (cycleGraph M) ⊤ on f 0, f (k - 1), f k, ..., f (N - 1)
    let gFun : Fin M → V := fun j ↦
      if j.val = 0 then f ⟨0, by omega⟩ else f ⟨j.val + (k - 2), by omega⟩
    have hg_inj : Function.Injective gFun := fun i j hij ↦ by
      dsimp [gFun] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (by omega)
      · have hv := congrArg Fin.val (f.injective hij)
        change 0 = j.val + (k - 2) at hv; omega
      · have hv := congrArg Fin.val (f.injective hij)
        change i.val + (k - 2) = 0 at hv; omega
      · have hv := congrArg Fin.val (f.injective hij)
        change i.val + (k - 2) = j.val + (k - 2) at hv
        exact Fin.ext (by omega)
    let D' := copyCycleTop gFun hg_inj
    have hnot_rb : ¬ C.IsRainbowGraphCopy D' := ih D'
    rw [isRainbowCopy_cycleGraph_iff C hM3 D'] at hnot_rb
    have hne_0_k1 : f ⟨0, by omega⟩ ≠ f ⟨k - 1, by omega⟩ := f.injective.ne (fun h ↦ by
      have hv := congrArg Fin.val h; change 0 = k - 1 at hv; omega)
    let chord := C.get (f ⟨0, by omega⟩) (f ⟨k - 1, by omega⟩) hne_0_k1
    have hcol_D' : ∀ j : Fin M,
        C.get (D' j) (D' (cycSucc j)) (D'.toHom.map_adj (cycAdj hM3 j)) =
          if j.val = 0 then chord else c ⟨j.val + (k - 2), by omega⟩ := fun j ↦ by
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte]
        have hj1 : (cycSucc j).val = 1 := by
          rw [cycSucc_val_of_lt (by omega), hj0]
        have hDj : D' j = f ⟨0, by omega⟩ := by
          rw [copyCycleTop_apply]; dsimp [gFun]; simp only [hj0, ↓reduceIte]
        have hDj1 : D' (cycSucc j) = f ⟨k - 1, by omega⟩ := by
          rw [copyCycleTop_apply]; dsimp [gFun]
          have h10 : (cycSucc j).val ≠ 0 := by omega
          simp only [h10, ↓reduceIte]
          exact congrArg f (Fin.ext (by change (cycSucc j).val + (k - 2) = k - 1; omega))
        exact get_congr_top C _ hne_0_k1 hDj hDj1
      · simp only [hj0, ↓reduceIte]
        have hDj : D' j = f ⟨j.val + (k - 2), by omega⟩ := by
          rw [copyCycleTop_apply]; dsimp [gFun]; simp only [hj0, ↓reduceIte]
        by_cases hjlt : j.val + 1 < M
        · have hj1 : (cycSucc j).val = j.val + 1 := cycSucc_val_of_lt hjlt
          have h10 : (cycSucc j).val ≠ 0 := by omega
          have hDj1 : D' (cycSucc j) = f (cycSucc ⟨j.val + (k - 2), by omega⟩) := by
            rw [copyCycleTop_apply]; dsimp [gFun]; simp only [h10, ↓reduceIte]
            apply congrArg f; apply Fin.ext
            rw [cycSucc_val_of_lt (n := N) (i := ⟨j.val + (k - 2), by omega⟩)
              (by change j.val + (k - 2) + 1 < N; omega)]
            change (cycSucc j).val + (k - 2) = j.val + (k - 2) + 1; omega
          exact get_congr_top C _ _ hDj hDj1
        · have hjM : j.val = M - 1 := by omega
          have hj1 : (cycSucc j).val = 0 := cycSucc_val_of_eq hjM
          have hDj1 : D' (cycSucc j) = f (cycSucc ⟨j.val + (k - 2), by omega⟩) := by
            rw [copyCycleTop_apply]; dsimp [gFun]; simp only [hj1, ↓reduceIte]
            apply congrArg f; apply Fin.ext
            exact (cycSucc_val_of_eq (n := N) (i := ⟨j.val + (k - 2), by omega⟩)
              (by change j.val + (k - 2) = N - 1; omega)).symm
          exact get_congr_top C _ _ hDj hDj1
    -- Since D' is not rainbow and c is injective, chord matches some index >= k - 1
    have hex_match : ∃ idx : Fin N, k - 1 ≤ idx.val ∧ chord = c idx := by
      by_contra hno
      push Not at hno
      apply hnot_rb
      intro i j hij
      dsimp only at hij
      rw [hcol_D' i, hcol_D' j] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (by omega)
      · exact absurd hij
          (hno ⟨j.val + (k - 2), by omega⟩ (by change k - 1 ≤ j.val + (k - 2); omega))
      · exact absurd hij.symm
          (hno ⟨i.val + (k - 2), by omega⟩ (by change k - 1 ≤ i.val + (k - 2); omega))
      · have hv := Fin.mk.inj (hc_inj hij)
        exact Fin.ext (by omega)
    obtain ⟨idx, hidx_ge, hchord_eq⟩ := hex_match
    -- Construct rainbow D : Copy (cycleGraph k) ⊤ on f 0, ..., f (k - 1)
    let dFun : Fin k → V := fun i ↦ f ⟨i.val, by omega⟩
    have hd_inj : Function.Injective dFun := fun i j hij ↦
      Fin.ext (Fin.mk.inj (f.injective hij))
    let D := copyCycleTop dFun hd_inj
    refine hfree D ((isRainbowCopy_cycleGraph_iff C hk D).mpr ?_)
    have hcol_D : ∀ i : Fin k,
        C.get (D i) (D (cycSucc i)) (D.toHom.map_adj (cycAdj hk i)) =
          if i.val < k - 1 then c ⟨i.val, by omega⟩ else c idx := fun i ↦ by
      by_cases hi : i.val < k - 1
      · simp only [hi, ↓reduceIte]
        have hi1 : (cycSucc i).val = i.val + 1 := cycSucc_val_of_lt (by omega)
        have hstep : (⟨(cycSucc i).val, by omega⟩ : Fin N) =
            cycSucc (⟨i.val, by omega⟩ : Fin N) := by
          apply Fin.ext
          rw [cycSucc_val_of_lt (n := N) (i := ⟨i.val, by omega⟩)
            (by change i.val + 1 < N; omega)]
          exact hi1
        exact get_congr_top C _ _ (copyCycleTop_apply ..)
          ((copyCycleTop_apply ..).trans (congrArg f hstep))
      · have hi_eq : i.val = k - 1 := by omega
        simp only [hi, ↓reduceIte, ← hchord_eq]
        have hi1 : (cycSucc i).val = 0 := cycSucc_val_of_eq hi_eq
        have hDi : D i = f ⟨k - 1, by omega⟩ :=
          (copyCycleTop_apply ..).trans (congrArg f (Fin.ext hi_eq))
        have hDi1 : D (cycSucc i) = f ⟨0, by omega⟩ :=
          (copyCycleTop_apply ..).trans (congrArg f (Fin.ext hi1))
        exact get_congr_swap_top C _ hne_0_k1 hDi hDi1
    intro i j hij
    dsimp only at hij
    rw [hcol_D i, hcol_D j] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (Fin.mk.inj (hc_inj hij))
    · have hv := congrArg Fin.val (hc_inj hij)
      change i.val = idx.val at hv; omega
    · have hv := congrArg Fin.val (hc_inj hij)
      change idx.val = j.val at hv; omega
    · exact Fin.ext (by omega)

/-- For all integers $k \ge 3$ and $t \ge 1$, $C_k \le C_{t(k-2)+2}$ in the rainbow-forbidden
preorder. -/
theorem rainbowPreorder_cycleGraph_mul_sub_two_add_two {k t : ℕ} (hk : 3 ≤ k) (ht : 1 ≤ t) :
    RainbowPreorder (cycleGraph k) (cycleGraph (t * (k - 2) + 2)) :=
  ⟨1, Nat.one_pos, fun _ _ C _ hfree ↦
    isRainbowFree_cycleGraph_mul_sub_two_add_two C hk ht hfree⟩

/-- For every integer $t \ge 2$, $C_4 \le C_{2t}$ in the rainbow-forbidden preorder. -/
theorem rainbowPreorder_cycleGraph_four_even {t : ℕ} (ht : 2 ≤ t) :
    RainbowPreorder (cycleGraph 4) (cycleGraph (2 * t)) := by
  have heq : (t - 1) * (4 - 2) + 2 = 2 * t := by omega
  rw [← heq]
  exact rainbowPreorder_cycleGraph_mul_sub_two_add_two (by omega) (by omega)

/-! #### Theorem `\ref{C4Ck}`: $C_4 \not\le C_k$ for Every Odd Integer $k$ -/

private def oddCycleColor (k m : ℕ) : Sym2 (Fin k ⊕ (Fin (m - k) × Bool)) → ℕ :=
  Sym2.lift ⟨fun u v ↦
    match u, v with
    | .inl i, .inl j =>
      if i = j then 1
      else if i.val % 2 = j.val % 2 then 1
      else max i.val j.val + 1
    | .inr p, .inr q =>
      if p.1 = q.1 ∧ p.2 ≠ q.2 then k + 1 + p.1.val else 1
    | .inl _, .inr _ => 1
    | .inr _, .inl _ => 1, by
    intro u v
    rcases u with i | p <;> rcases v with j | q
    · dsimp
      by_cases hij : i = j
      · subst hij; rfl
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte, Nat.max_comm]
        by_cases hp : i.val % 2 = j.val % 2 <;> simp [hp, eq_comm]
    · rfl
    · rfl
    · dsimp
      by_cases h1 : p.1 = q.1
      · rw [h1]
        by_cases h2 : p.2 = q.2 <;> simp [h2, eq_comm]
      · have h1' : q.1 ≠ p.1 := Ne.symm h1
        simp [h1, h1']⟩

private lemma fin4_bool_const_or_two_transitions_aux :
    ∀ x0 x1 x2 x3 : Bool,
      let b : Fin 4 → Bool := ![x0, x1, x2, x3]
      (∀ i, b i = true) ∨ (∀ i, b i = false) ∨
        ∃ i₁ i₂ : Fin 4, i₁ ≠ i₂ ∧ b i₁ ≠ b (i₁ + 1) ∧ b i₂ ≠ b (i₂ + 1) := by
  decide

private lemma fin4_bool_const_or_two_transitions (b : Fin 4 → Bool) :
    (∀ i, b i = true) ∨ (∀ i, b i = false) ∨
      ∃ i₁ i₂ : Fin 4, i₁ ≠ i₂ ∧ b i₁ ≠ b (i₁ + 1) ∧ b i₂ ≠ b (i₂ + 1) := by
  have heq : ∀ j : Fin 4, ![b 0, b 1, b 2, b 3] j = b j := fun j ↦ by fin_cases j <;> rfl
  rcases fin4_bool_const_or_two_transitions_aux (b 0) (b 1) (b 2) (b 3) with
    ht | hf | ⟨i₁, i₂, hne, h1, h2⟩
  · exact Or.inl fun j ↦ (heq j).symm.trans (ht j)
  · exact Or.inr (Or.inl fun j ↦ (heq j).symm.trans (hf j))
  · refine Or.inr (Or.inr ⟨i₁, i₂, hne, ?_, ?_⟩)
    · rwa [heq i₁, heq (i₁ + 1)] at h1
    · rwa [heq i₂, heq (i₂ + 1)] at h2

/-- For every odd integer $k$, $C_4 \not\le C_k$ in the rainbow-forbidden preorder. -/
theorem not_rainbowPreorder_cycleGraph_four_odd {k : ℕ} (hodd : Odd k) :
    ¬ RainbowPreorder (cycleGraph 4) (cycleGraph k) := by
  rcases hodd with ⟨r, rfl⟩
  rcases eq_or_ne r 0 with rfl | hr0
  · -- Case k = 1: cycleGraph 1 = ⊥ has a vacuous rainbow copy in every nonempty graph
    refine not_rainbowPreorder_of_forall fun t ht ↦ ?_
    obtain ⟨n, C, hcnt, hfree4⟩ :=
      exists_isRainbowFree_of_isInFamilyH (isInFamilyH_cycleGraph (k := 4) (by omega)) (t := t)
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      have hempty : C.usedColors = ∅ := by
        ext c
        simp only [EdgeLabeling.mem_usedColors_iff, Set.mem_empty_iff_false, iff_false, not_exists]
        rintro ⟨s, _⟩
        exact Fin.elim0 (Quot.out s).1
      have hc0 : C.colorCount = 0 := by rw [EdgeLabeling.colorCount_def, hempty, Set.ncard_empty]
      omega
    let f : Copy (cycleGraph 1) (⊤ : SimpleGraph (Fin n)) :=
      copyCycleTop (fun _ ↦ ⟨0, hn_pos⟩) (Function.injective_of_subsingleton _)
    have hf : C.IsRainbowGraphCopy f := fun ⟨s, hs⟩ ↦
      Sym2.ind (fun u v h ↦ False.elim (@cycleGraph_one_adj u v h)) s hs
    exact ⟨n, C, hcnt, hfree4, fun hfree1 ↦ hfree1 f hf⟩
  · -- Case k = 2 * r + 1 ≥ 3 (L1011–1062)
    set k := 2 * r + 1
    have hk3 : 3 ≤ k := by omega
    refine not_rainbowPreorder_of_forall_finite fun t ht ↦ ?_
    let m := max t k
    have hm_t : t ≤ m := le_max_left t k
    have hm_k : k ≤ m := le_max_right t k
    let V := Fin k ⊕ (Fin (m - k) × Bool)
    let C : TopEdgeLabeling V ℕ := EdgeLabeling.ofSym2 ⊤ (oddCycleColor k m)
    refine ⟨V, inferInstance, ℕ, C, ?_, ?_, ?_⟩
    · -- 1. Color count ≥ m ≥ t
      refine hm_t.trans (C.le_colorCount_of_injective_fin C.finite_usedColors
        (fun idx : Fin m ↦ idx.val + 1)
        (fun a b hab ↦ by dsimp at hab; exact Fin.ext (by omega))
        (fun idx ↦ ?_))
      by_cases h0 : idx.val = 0
      · -- Color 1 realized on (.inl 0, .inl (k - 1)) since k is odd
        have hne_fin : (⟨0, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; change 0 = k - 1 at hv; omega
        have hne : (Sum.inl ⟨0, by omega⟩ : V) ≠ Sum.inl ⟨k - 1, by omega⟩ :=
          fun h ↦ hne_fin (Sum.inl.inj h)
        refine ⟨⟨s(.inl ⟨0, by omega⟩, .inl ⟨k - 1, by omega⟩), hne⟩, ?_⟩
        have hpar : (0 : ℕ) % 2 = (k - 1) % 2 := by dsimp [k]; omega
        simp [C, EdgeLabeling.ofSym2_apply, oddCycleColor, hpar, h0]
      · by_cases hlt : idx.val < k
        · -- Colors 2..k realized on (.inl (idx - 1), .inl idx)
          have hne_fin : (⟨idx.val - 1, by omega⟩ : Fin k) ≠ ⟨idx.val, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; change idx.val - 1 = idx.val at hv; omega
          have hne : (Sum.inl ⟨idx.val - 1, by omega⟩ : V) ≠ Sum.inl ⟨idx.val, by omega⟩ :=
            fun h ↦ hne_fin (Sum.inl.inj h)
          refine ⟨⟨s(.inl ⟨idx.val - 1, by omega⟩, .inl ⟨idx.val, by omega⟩), hne⟩, ?_⟩
          have hpar : (idx.val - 1) % 2 ≠ idx.val % 2 := by omega
          simp only [C, EdgeLabeling.ofSym2_apply, oddCycleColor, Sym2.lift_mk, hne_fin,
            ↓reduceIte]
          change (if (idx.val - 1) % 2 = idx.val % 2 then 1
            else max (idx.val - 1) idx.val + 1) = idx.val + 1
          simp only [hpar, ↓reduceIte]
          omega
        · -- Colors (k + 1)..m realized on matching edges (.inr (j, false), .inr (j, true))
          let j : Fin (m - k) := ⟨idx.val - k, by omega⟩
          have hne : (Sum.inr (j, false) : V) ≠ Sum.inr (j, true) := by simp
          refine ⟨⟨s(.inr (j, false), .inr (j, true)), hne⟩, ?_⟩
          change oddCycleColor k m s(.inr (j, false), .inr (j, true)) = idx.val + 1
          simp [oddCycleColor, j]
          omega
    · -- 2. C is rainbow C_4-free
      intro f hf
      have hc4_inj := (isRainbowCopy_cycleGraph_iff C (by omega) f).mp hf
      let edgeCol : Fin 4 → ℕ := fun i ↦
        C.get (f i) (f (i + 1)) (f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) i))
      have hedge_inj : Function.Injective edgeCol := by
        have heq_fn : edgeCol = fun i : Fin 4 ↦
            C.get (f i) (f (cycSucc i)) (f.toHom.map_adj (cycAdj (by omega) i)) := by
          funext i
          exact get_congr_top C _ _ rfl (congrArg f (cycSucc_eq_add_one i).symm)
        rwa [heq_fn]
      rcases fin4_bool_const_or_two_transitions (fun i ↦ (f i).isLeft) with
        hallL | hallR | ⟨i₁, i₂, hi12, hb1, hb2⟩
      · -- Subcase 2a: all 4 vertices in .inl (Fin k)
        have hex_a : ∀ i : Fin 4, ∃ x : Fin k, f i = .inl x := fun i ↦ by
          rcases hfi : f i with x | y
          · exact ⟨x, rfl⟩
          · have := hallL i; simp [hfi] at this
        choose a ha using hex_a
        have ha_inj : Function.Injective a := fun i j hij ↦ by
          have hfij : f i = f j := by rw [ha i, ha j, hij]
          exact f.injective hfij
        have hedge_inl : ∀ i : Fin 4,
            edgeCol i =
              if (a i).val % 2 = (a (i + 1)).val % 2 then 1
              else max (a i).val (a (i + 1)).val + 1 := fun i ↦ by
          have hne_i : i ≠ i + 1 := by fin_cases i <;> decide
          have hne_a : a i ≠ a (i + 1) := ha_inj.ne hne_i
          dsimp [edgeCol]
          rw [EdgeLabeling.ofSym2_get, ha i, ha (i + 1)]
          simp [oddCycleColor, hne_a]
        let S : Finset (Fin k) := Finset.univ.image a
        let m_max : Fin k := S.max' (Finset.image_nonempty.mpr Finset.univ_nonempty)
        obtain ⟨i₀, _, hi₀_eq⟩ := Finset.mem_image.mp (Finset.max'_mem S _)
        have ha_le : ∀ j : Fin 4, (a j).val ≤ (a i₀).val := fun j ↦ by
          have hle : a j ≤ S.max' (Finset.image_nonempty.mpr Finset.univ_nonempty) :=
            Finset.le_max' S (a j) (Finset.mem_image_of_mem a (Finset.mem_univ j))
          rw [← hi₀_eq] at hle
          exact hle
        have ha_lt : ∀ j : Fin 4, j ≠ i₀ → (a j).val < (a i₀).val := fun j hj ↦ by
          have hle := ha_le j
          have hne : (a j).val ≠ (a i₀).val := fun hv ↦ hj (ha_inj (Fin.ext hv))
          omega
        have hi0_ne_1 : i₀ + 1 ≠ i₀ := by fin_cases i₀ <;> decide
        have hi0_ne_3 : i₀ + 3 ≠ i₀ := by fin_cases i₀ <;> decide
        have h3_add_1 : (i₀ + 3) + 1 = i₀ := by fin_cases i₀ <;> decide
        have he_i0 : edgeCol i₀ =
            if (a i₀).val % 2 = (a (i₀ + 1)).val % 2 then 1 else (a i₀).val + 1 := by
          rw [hedge_inl i₀]
          have hlt := ha_lt (i₀ + 1) hi0_ne_1
          have hmax : max (a i₀).val (a (i₀ + 1)).val = (a i₀).val := by omega
          rw [hmax]
        have he_i3 : edgeCol (i₀ + 3) =
            if (a (i₀ + 3)).val % 2 = (a i₀).val % 2 then 1 else (a i₀).val + 1 := by
          rw [hedge_inl (i₀ + 3), h3_add_1]
          have hlt := ha_lt (i₀ + 3) hi0_ne_3
          have hmax : max (a (i₀ + 3)).val (a i₀).val = (a i₀).val := by omega
          rw [hmax]
        have hcol_ne_03 : edgeCol i₀ ≠ edgeCol (i₀ + 3) := hedge_inj.ne hi0_ne_3.symm
        -- One of edgeCol i₀, edgeCol (i₀ + 3) is 1, and neighbors have opposite parity
        have hpar_opp_and_one :
            (edgeCol i₀ = 1 ∨ edgeCol (i₀ + 3) = 1) ∧
              (a (i₀ + 1)).val % 2 ≠ (a (i₀ + 3)).val % 2 := by
          by_cases hp1 : (a i₀).val % 2 = (a (i₀ + 1)).val % 2 <;>
            by_cases hp3 : (a (i₀ + 3)).val % 2 = (a i₀).val % 2
          · rw [he_i0, he_i3] at hcol_ne_03; simp [hp1, hp3] at hcol_ne_03
          · exact ⟨Or.inl (by rw [he_i0]; simp [hp1]), by omega⟩
          · exact ⟨Or.inr (by rw [he_i3]; simp [hp3]), by omega⟩
          · rw [he_i0, he_i3] at hcol_ne_03; simp [hp1, hp3] at hcol_ne_03
        rcases hpar_opp_and_one with ⟨hone, hpar_opp⟩
        have hp2 : (a (i₀ + 1)).val % 2 = (a (i₀ + 2)).val % 2 ∨
            (a (i₀ + 2)).val % 2 = (a (i₀ + 3)).val % 2 := by omega
        rcases hp2 with hp12 | hp23
        · have he1 : edgeCol (i₀ + 1) = 1 := by
            have hadd : (i₀ + 1) + 1 = i₀ + 2 := by fin_cases i₀ <;> decide
            rw [hedge_inl (i₀ + 1), hadd]
            simp [hp12]
          rcases hone with h0 | h3
          · exact absurd (hedge_inj (he1.trans h0.symm)) (by fin_cases i₀ <;> decide)
          · exact absurd (hedge_inj (he1.trans h3.symm)) (by fin_cases i₀ <;> decide)
        · have he2 : edgeCol (i₀ + 2) = 1 := by
            have hadd : (i₀ + 2) + 1 = i₀ + 3 := by fin_cases i₀ <;> decide
            rw [hedge_inl (i₀ + 2), hadd]
            simp [hp23]
          rcases hone with h0 | h3
          · exact absurd (hedge_inj (he2.trans h0.symm)) (by fin_cases i₀ <;> decide)
          · exact absurd (hedge_inj (he2.trans h3.symm)) (by fin_cases i₀ <;> decide)
      · -- Subcase 2b: all 4 vertices in .inr (matching coloring has no two consecutive match edges)
        have hex_p : ∀ i : Fin 4, ∃ p : Fin (m - k) × Bool, f i = .inr p := fun i ↦ by
          rcases hfi : f i with x | p
          · have := hallR i; simp [hfi] at this
          · exact ⟨p, rfl⟩
        choose p hp using hex_p
        have hp_inj : Function.Injective p := fun i j hij ↦ by
          have hfij : f i = f j := by rw [hp i, hp j, hij]
          exact f.injective hfij
        let isM : Fin 4 → Fin 4 → Prop := fun i j ↦ (p i).1 = (p j).1 ∧ (p i).2 ≠ (p j).2
        have hnonM_one : ∀ i : Fin 4, ¬ isM i (i + 1) → edgeCol i = 1 := fun i hnm ↦ by
          dsimp [edgeCol]
          rw [EdgeLabeling.ofSym2_get, hp i, hp (i + 1)]
          dsimp [oddCycleColor]
          exact ite_eq_right_iff.mpr fun h ↦ (hnm h).elim
        have hadj_not_both : ∀ i : Fin 4, ¬ (isM i (i + 1) ∧ isM (i + 1) (i + 2)) := by
          rintro i ⟨⟨h1, hb1⟩, ⟨h2, hb2⟩⟩
          have hb_eq : (p i).2 = (p (i + 2)).2 := by
            revert hb1 hb2
            cases (p i).2 <;> cases (p (i + 1)).2 <;> cases (p (i + 2)).2 <;> decide
          have hp_eq : p i = p (i + 2) := Prod.ext (h1.trans h2) hb_eq
          exact absurd (hp_inj hp_eq) (by fin_cases i <;> decide)
        have h01 : edgeCol 0 = 1 ∨ edgeCol 1 = 1 := by
          by_cases hm : isM 0 1
          · exact Or.inr (hnonM_one 1 fun hm' ↦ hadj_not_both 0 ⟨hm, hm'⟩)
          · exact Or.inl (hnonM_one 0 hm)
        have h23 : edgeCol 2 = 1 ∨ edgeCol 3 = 1 := by
          by_cases hm : isM 2 3
          · exact Or.inr (hnonM_one 3 fun hm' ↦ hadj_not_both 2 ⟨hm, hm'⟩)
          · exact Or.inl (hnonM_one 2 hm)
        rcases h01 with hc1 | hc1 <;> rcases h23 with hc2 | hc2 <;>
          exact absurd (hedge_inj (hc1.trans hc2.symm)) (by decide)
      · -- Subcase 2c: vertices in both .inl and .inr give ≥ 2 cross edges of color 1
        have hcross_one : ∀ i : Fin 4, (f i).isLeft ≠ (f (i + 1)).isLeft → edgeCol i = 1 := by
          intro i hbi
          dsimp [edgeCol]
          rw [EdgeLabeling.ofSym2_get]
          rcases h1 : f i with x | p <;> rcases h2 : f (i + 1) with y | q
          · rw [h1, h2] at hbi; simp at hbi
          · rfl
          · rfl
          · rw [h1, h2] at hbi; simp at hbi
        exact hi12 (hedge_inj ((hcross_one i₁ hb1).trans (hcross_one i₂ hb2).symm))
    · -- 3. C contains a rainbow copy of cycleGraph k on .inl (Fin k)
      rw [EdgeLabeling.not_isRainbowFree_iff]
      let f : Copy (cycleGraph k) (⊤ : SimpleGraph V) :=
        copyCycleTop (fun i : Fin k ↦ .inl i) Sum.inl_injective
      refine ⟨f, (isRainbowCopy_cycleGraph_iff C hk3 f).mpr ?_⟩
      have hcol : ∀ i : Fin k,
          C.get (f i) (f (cycSucc i)) (f.toHom.map_adj (cycAdj hk3 i)) =
            if i.val < k - 1 then i.val + 2 else 1 := fun i ↦ by
        rw [EdgeLabeling.ofSym2_get]
        simp only [f, copyCycleTop_apply, oddCycleColor, Sym2.lift_mk]
        by_cases hi : i.val < k - 1
        · have hi1 : (cycSucc i).val = i.val + 1 := cycSucc_val_of_lt (by omega)
          have hne : i ≠ cycSucc i := fun h ↦ by
            have hv := congrArg Fin.val h; rw [hi1] at hv; omega
          have hpar : i.val % 2 ≠ (cycSucc i).val % 2 := by rw [hi1]; omega
          simp only [hi, hne, hpar, ↓reduceIte]
          rw [hi1]; omega
        · have hi_eq : i.val = k - 1 := by omega
          have hi1 : (cycSucc i).val = 0 := cycSucc_val_of_eq hi_eq
          have hne : i ≠ cycSucc i := fun h ↦ by
            have hv := congrArg Fin.val h; rw [hi1, hi_eq] at hv; omega
          have hpar : i.val % 2 = (cycSucc i).val % 2 := by
            rw [hi1, hi_eq]; dsimp [k]; omega
          simp [hi, hne, hpar]
      intro i j hij
      dsimp only at hij
      rw [hcol i, hcol j] at hij
      split_ifs at hij with hi hj hj <;> exact Fin.ext (by omega)

/-! ### 2. Section 4.2: Paths vs Cycles (`Theorem \ref{Pk_Ck-2}` and `Theorem \ref{P6C5}`) -/

/-- When $k \le l$ and $3 \le l$, `pathGraph k` embeds as a subgraph of `cycleGraph l`. -/
theorem pathGraph_isContained_cycleGraph {k l : ℕ} (hkl : k ≤ l) (hl : 3 ≤ l) :
    pathGraph k ⊑ cycleGraph l := by
  refine ⟨⟨⟨Fin.castLE hkl, fun {u v} huv ↦ ?_⟩, Fin.castLE_injective hkl⟩⟩
  rw [pathGraph_adj] at huv
  rcases huv with h1 | h2
  · have hstep : Fin.castLE hkl v = cycSucc (Fin.castLE hkl u) := by
      apply Fin.ext
      rw [cycSucc_val_of_lt (by change u.val + 1 < l; omega)]
      exact h1.symm
    rw [hstep]
    exact cycAdj hl _
  · have hstep : Fin.castLE hkl u = cycSucc (Fin.castLE hkl v) := by
      apply Fin.ext
      rw [cycSucc_val_of_lt (by change v.val + 1 < l; omega)]
      exact h2.symm
    rw [hstep]
    exact (cycAdj hl _).symm

/-- When $k \le l$ and $3 \le l$, $P_k \le C_l$ in the rainbow-forbidden preorder. -/
theorem rainbowPreorder_pathGraph_cycleGraph_of_le {k l : ℕ} (hkl : k ≤ l) (hl : 3 ≤ l) :
    RainbowPreorder (pathGraph k) (cycleGraph l) :=
  RainbowPreorder.of_isContained (pathGraph_isContained_cycleGraph hkl hl)

private def pathCycleColor (k n : ℕ) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun u v ↦
    let a := min u.val v.val
    let b := max u.val v.val
    if a + 1 = b ∧ b ≤ k - 4 then b
    else if a = 0 ∧ k - 3 ≤ b then b
    else n, by
    intro u v
    dsimp only
    rw [Nat.min_comm, Nat.max_comm]⟩

/-- For every integer $k \ge 5$, $P_k \not\le C_{k-2}$ in the rainbow-forbidden preorder. -/
theorem not_rainbowPreorder_pathGraph_cycleGraph_sub_two {k : ℕ} (hk : 5 ≤ k) :
    ¬ RainbowPreorder (pathGraph k) (cycleGraph (k - 2)) := by
  refine not_rainbowPreorder_of_forall fun t ht ↦ ?_
  let n := max t (k - 2)
  have hn_t : t ≤ n := le_max_left t (k - 2)
  have hn_k : k - 2 ≤ n := le_max_right t (k - 2)
  let C : TopEdgeLabeling (Fin n) ℕ := EdgeLabeling.ofSym2 ⊤ (pathCycleColor k n)
  refine ⟨n, C, ?_, ?_, ?_⟩
  · -- 1. Colors 1..n all appear, so t ≤ n ≤ C.colorCount
    refine hn_t.trans (C.le_colorCount_of_injective_fin C.finite_usedColors
      (fun r : Fin n ↦ r.val + 1)
      (fun a b hab ↦ by dsimp at hab; exact Fin.ext (by omega))
      (fun r ↦ ?_))
    by_cases hr1 : r.val + 1 ≤ k - 4
    · have hne : (⟨r.val, by omega⟩ : Fin n) ≠ ⟨r.val + 1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; change r.val = r.val + 1 at hv; omega
      refine ⟨⟨s(⟨r.val, by omega⟩, ⟨r.val + 1, by omega⟩), hne⟩, ?_⟩
      simp only [C, EdgeLabeling.ofSym2_apply, pathCycleColor, Sym2.lift_mk]
      have hmin : min r.val (r.val + 1) = r.val := by omega
      have hmax : max r.val (r.val + 1) = r.val + 1 := by omega
      rw [hmin, hmax]
      simp [hr1]
    · by_cases hr2 : r.val + 1 < n
      · have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨r.val + 1, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; change 0 = r.val + 1 at hv; omega
        refine ⟨⟨s(⟨0, by omega⟩, ⟨r.val + 1, by omega⟩), hne⟩, ?_⟩
        simp only [C, EdgeLabeling.ofSym2_apply, pathCycleColor, Sym2.lift_mk]
        have hmin : min 0 (r.val + 1) = 0 := by omega
        have hmax : max 0 (r.val + 1) = r.val + 1 := by omega
        have hk3 : k - 3 ≤ r.val + 1 := by omega
        rw [hmin, hmax]
        simp [hr1, hk3]
      · have hr_eq : r.val + 1 = n := by omega
        have hne : (⟨k - 4, by omega⟩ : Fin n) ≠ ⟨k - 3, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; change k - 4 = k - 3 at hv; omega
        refine ⟨⟨s(⟨k - 4, by omega⟩, ⟨k - 3, by omega⟩), hne⟩, ?_⟩
        simp only [C, EdgeLabeling.ofSym2_apply, pathCycleColor, Sym2.lift_mk]
        have hmin : min (k - 4) (k - 3) = k - 4 := by omega
        have hmax : max (k - 4) (k - 3) = k - 3 := by omega
        have hn1 : ¬ (k - 3 ≤ k - 4) := by omega
        have hn2 : k - 4 ≠ 0 := by omega
        rw [hmin, hmax, hr_eq]
        simp [hn1, hn2]
  · -- 2. C is rainbow P_k-free
    intro f hf
    have hpk_inj := (isRainbowCopy_pathGraph_iff C f).mp hf
    let col : Fin (k - 1) → ℕ := fun i ↦
      C.get (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩)
        (f.toHom.map_adj (by simp [pathGraph_adj]))
    have hcol_inj : Function.Injective col := hpk_inj
    let zeroV : Fin n := ⟨0, by omega⟩
    let S₀ : Finset (Fin (k - 1)) :=
      Finset.univ.filter (fun i : Fin (k - 1) ↦
        f ⟨i.val, by omega⟩ = zeroV ∨ f ⟨i.val + 1, by omega⟩ = zeroV)
    -- At most 2 edges of P_k are incident with vertex 0
    have hS0_le : S₀.card ≤ 2 := by
      by_cases hex : ∃ idx : Fin k, f idx = zeroV
      · obtain ⟨idx, hidx⟩ := hex
        have hsub : S₀ ⊆
            (if h : idx.val < k - 1 then {⟨idx.val, h⟩} else ∅) ∪
              (if 1 ≤ idx.val then {⟨idx.val - 1, by omega⟩} else ∅) := by
          intro i hi
          rw [Finset.mem_filter] at hi
          rw [Finset.mem_union]
          rcases hi.2 with hleft | hright
          · left
            have heq := congrArg Fin.val (f.injective (hleft.trans hidx.symm))
            change i.val = idx.val at heq
            have hlt : idx.val < k - 1 := by omega
            simp only [hlt, ↓reduceDIte, Finset.mem_singleton]
            exact Fin.ext heq
          · right
            have heq := congrArg Fin.val (f.injective (hright.trans hidx.symm))
            change i.val + 1 = idx.val at heq
            have hge : 1 ≤ idx.val := by omega
            simp only [hge, ↓reduceIte, Finset.mem_singleton]
            exact Fin.ext (by change i.val = idx.val - 1; omega)
        have hA1 : (if h : idx.val < k - 1 then
            ({⟨idx.val, h⟩} : Finset (Fin (k - 1))) else ∅).card ≤ 1 := by split_ifs <;> simp
        have hA2 : (if 1 ≤ idx.val then
            ({⟨idx.val - 1, by omega⟩} : Finset (Fin (k - 1))) else ∅).card ≤ 1 := by
          split_ifs <;> simp
        have hle1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        omega
      · push Not at hex
        have hempty : S₀ = ∅ := by ext i; simp [S₀, hex]
        rw [hempty]; simp
    -- Every edge avoiding vertex 0 has color in {n} ∪ [2, k - 4]
    let pal : Finset ℕ := insert n (Finset.Icc 2 (k - 4))
    have hpal_mem : ∀ i ∈ Finset.univ \ S₀, col i ∈ pal := by
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_filter, not_and, not_or] at hi
      obtain ⟨hnu, hnv⟩ := hi.2 (Finset.mem_univ i)
      have hu_pos : 1 ≤ (f ⟨i.val, by omega⟩).val := by
        have hne0 : (f ⟨i.val, by omega⟩).val ≠ 0 := fun h ↦ hnu (Fin.ext h)
        omega
      have hv_pos : 1 ≤ (f ⟨i.val + 1, by omega⟩).val := by
        have hne0 : (f ⟨i.val + 1, by omega⟩).val ≠ 0 := fun h ↦ hnv (Fin.ext h)
        omega
      have huv_ne : (f ⟨i.val, by omega⟩).val ≠ (f ⟨i.val + 1, by omega⟩).val := fun h ↦ by
        have hidx := congrArg Fin.val (f.injective (Fin.ext h))
        change i.val = i.val + 1 at hidx; omega
      dsimp [col]
      rw [EdgeLabeling.ofSym2_get]
      simp only [pathCycleColor, Sym2.lift_mk]
      set a := min (f ⟨i.val, by omega⟩).val (f ⟨i.val + 1, by omega⟩).val
      set b := max (f ⟨i.val, by omega⟩).val (f ⟨i.val + 1, by omega⟩).val
      have ha1 : 1 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      split_ifs with hc1 hc2
      · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨hb2, hc1.2⟩)
      · exact absurd hc2.1 (by omega)
      · exact Finset.mem_insert_self n _
    have himg_sub : (Finset.univ \ S₀).image col ⊆ pal := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      exact hpal_mem i hi
    have hcard_sdiff : k - 3 ≤ (Finset.univ \ S₀).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₀), Finset.card_fin]
      omega
    have hpal_card : (insert n (Finset.Icc 2 (k - 4))).card ≤ k - 4 := by
      have hle := Finset.card_insert_le n (Finset.Icc 2 (k - 4))
      rw [Nat.card_Icc] at hle
      omega
    have himg_card : ((Finset.univ \ S₀).image col).card = (Finset.univ \ S₀).card :=
      Finset.card_image_of_injective _ hcol_inj
    have hle_pal : ((Finset.univ \ S₀).image col).card ≤
        (insert n (Finset.Icc 2 (k - 4))).card := Finset.card_le_card himg_sub
    omega
  · -- 3. C contains a rainbow copy of cycleGraph (k - 2) on 0, 1, ..., k - 3
    rw [EdgeLabeling.not_isRainbowFree_iff]
    have hk2 : 3 ≤ k - 2 := by omega
    let g := copyCycleTop (Fin.castLE hn_k) (Fin.castLE_injective hn_k)
    refine ⟨g, (isRainbowCopy_cycleGraph_iff C hk2 g).mpr ?_⟩
    have hcol_g : ∀ i : Fin (k - 2),
        C.get (g i) (g (cycSucc i)) (g.toHom.map_adj (cycAdj hk2 i)) =
          if i.val < k - 4 then i.val + 1
          else if i.val = k - 4 then n
          else k - 3 := fun i ↦ by
      rw [EdgeLabeling.ofSym2_get]
      simp only [g, copyCycleTop_apply, pathCycleColor, Sym2.lift_mk, Fin.val_castLE]
      by_cases hi1 : i.val < k - 4
      · have hadd : (cycSucc i).val = i.val + 1 := cycSucc_val_of_lt (by omega)
        rw [hadd]
        have hmin : min i.val (i.val + 1) = i.val := by omega
        have hmax : max i.val (i.val + 1) = i.val + 1 := by omega
        have hle4 : i.val + 1 ≤ k - 4 := by omega
        rw [hmin, hmax]
        simp [hi1, hle4]
      · by_cases hi2 : i.val = k - 4
        · have hadd : (cycSucc i).val = k - 3 := by
            rw [cycSucc_val_of_lt (by omega)]; omega
          rw [hadd, hi2]
          have hmin : min (k - 4) (k - 3) = k - 4 := by omega
          have hmax : max (k - 4) (k - 3) = k - 3 := by omega
          have hn1 : ¬ (k - 3 ≤ k - 4) := by omega
          have hn2 : k - 4 ≠ 0 := by omega
          rw [hmin, hmax]
          simp [hn1, hn2]
        · have hi3 : i.val = k - 3 := by omega
          have hadd : (cycSucc i).val = 0 := cycSucc_val_of_eq (by omega)
          rw [hadd, hi3]
          have hmin : min (k - 3) 0 = 0 := by omega
          have hmax : max (k - 3) 0 = k - 3 := by omega
          have hn1 : ¬ (k - 3 ≤ k - 4) := by omega
          have hn2 : ¬ (k - 3 < k - 4) := by omega
          have hn3 : k - 3 ≠ k - 4 := by omega
          rw [hmin, hmax]
          simp [hn1, hn2, hn3]
    intro i j hij
    dsimp only at hij
    rw [hcol_g i, hcol_g j] at hij
    split_ifs at hij <;> exact Fin.ext (by omega)

/-! #### Theorem `\ref{P6C5}`: $P_6 \le C_5$ -/

private lemma inj_vec_1_5 {V : Type*} {x : Fin 5 → V} (hx : Function.Injective x)
    {v : V} (hv : v ∉ Set.range x) (i : Fin 5) :
    Function.Injective ![v, x i, x (i + 1), x (i + 2), x (i + 3), x (i + 4)] := by
  have hv_ne : ∀ j : Fin 5, v ≠ x j := fun j h ↦ hv ⟨j, h.symm⟩
  intro a b hab
  fin_cases a <;> fin_cases b <;> dsimp at hab <;>
    first
    | rfl
    | exact absurd hab (hv_ne _)
    | exact absurd hab.symm (hv_ne _)
    | exact absurd (hx hab) (by fin_cases i <;> decide)

private lemma inj_vec_2_4 {V : Type*} {x : Fin 5 → V} (hx : Function.Injective x)
    {z y : V} (hz : z ∉ Set.range x) (hy : y ∉ Set.range x) (hzy : z ≠ y)
    {j₀ j₁ j₂ j₃ : Fin 5} (h01 : j₀ ≠ j₁) (h02 : j₀ ≠ j₂) (h03 : j₀ ≠ j₃)
    (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃) :
    Function.Injective ![z, y, x j₀, x j₁, x j₂, x j₃] := by
  have hz_ne : ∀ j : Fin 5, z ≠ x j := fun j h ↦ hz ⟨j, h.symm⟩
  have hy_ne : ∀ j : Fin 5, y ≠ x j := fun j h ↦ hy ⟨j, h.symm⟩
  intro a b hab
  fin_cases a <;> fin_cases b <;> dsimp at hab <;>
    first
    | rfl
    | exact absurd hab hzy | exact absurd hab.symm hzy
    | exact absurd hab (hz_ne _) | exact absurd hab.symm (hz_ne _)
    | exact absurd hab (hy_ne _) | exact absurd hab.symm (hy_ne _)
    | exact absurd (hx hab) h01 | exact absurd (hx hab) h01.symm
    | exact absurd (hx hab) h02 | exact absurd (hx hab) h02.symm
    | exact absurd (hx hab) h03 | exact absurd (hx hab) h03.symm
    | exact absurd (hx hab) h12 | exact absurd (hx hab) h12.symm
    | exact absurd (hx hab) h13 | exact absurd (hx hab) h13.symm
    | exact absurd (hx hab) h23 | exact absurd (hx hab) h23.symm

private lemma inj_vec_3_3 {V : Type*} {x : Fin 5 → V} (hx : Function.Injective x)
    {y₀ y₁ y₂ : V} (h0 : y₀ ∉ Set.range x) (h1 : y₁ ∉ Set.range x) (h2 : y₂ ∉ Set.range x)
    (hy01 : y₀ ≠ y₁) (hy02 : y₀ ≠ y₂) (hy12 : y₁ ≠ y₂)
    {j₀ j₁ j₂ : Fin 5} (hj01 : j₀ ≠ j₁) (hj02 : j₀ ≠ j₂) (hj12 : j₁ ≠ j₂) :
    Function.Injective ![y₀, y₁, y₂, x j₀, x j₁, x j₂] := by
  have hn0 : ∀ j : Fin 5, y₀ ≠ x j := fun j h ↦ h0 ⟨j, h.symm⟩
  have hn1 : ∀ j : Fin 5, y₁ ≠ x j := fun j h ↦ h1 ⟨j, h.symm⟩
  have hn2 : ∀ j : Fin 5, y₂ ≠ x j := fun j h ↦ h2 ⟨j, h.symm⟩
  intro a b hab
  fin_cases a <;> fin_cases b <;> dsimp at hab <;>
    first
    | rfl
    | exact absurd hab hy01 | exact absurd hab.symm hy01
    | exact absurd hab hy02 | exact absurd hab.symm hy02
    | exact absurd hab hy12 | exact absurd hab.symm hy12
    | exact absurd hab (hn0 _) | exact absurd hab.symm (hn0 _)
    | exact absurd hab (hn1 _) | exact absurd hab.symm (hn1 _)
    | exact absurd hab (hn2 _) | exact absurd hab.symm (hn2 _)
    | exact absurd (hx hab) hj01 | exact absurd (hx hab) hj01.symm
    | exact absurd (hx hab) hj02 | exact absurd (hx hab) hj02.symm
    | exact absurd (hx hab) hj12 | exact absurd (hx hab) hj12.symm

private lemma exists_c5_setup {V K : Type*} (C : TopEdgeLabeling V K)
    {f : Copy (cycleGraph 5) ⊤} (hf : C.IsRainbowGraphCopy f) :
    ∃ (bad : Set K) (ccyc : Fin 5 → K),
      bad.Finite ∧ bad.ncard ≤ 10 ∧
      Function.Injective ccyc ∧
      (∀ {i j : Fin 5} (hij : i ≠ j), C.get (f i) (f j) (f.injective.ne hij) ∈ bad) ∧
      (∀ i : Fin 5, ccyc i ∈ bad) ∧
      (∀ (a b : Fin 5), b = a + 1 → ∀ (h : f a ≠ f b), C.get (f a) (f b) h = ccyc a) ∧
      (∀ (a b : Fin 5), a = b + 1 → ∀ (h : f a ≠ f b), C.get (f a) (f b) h = ccyc b) := by
  classical
  have hx : Function.Injective f := f.injective
  have hc5_inj := (isRainbowCopy_cycleGraph_iff C (by omega) f).mp hf
  let ccyc : Fin 5 → K := fun i ↦
    C.get (f i) (f (i + 1)) (hx.ne (by fin_cases i <;> decide))
  have hccyc_inj : Function.Injective ccyc := by
    have heq_fn : ccyc = fun i : Fin 5 ↦
        C.get (f i) (f (cycSucc i)) (f.toHom.map_adj (cycAdj (by omega) i)) := by
      funext i
      exact get_congr_top C _ _ rfl (congrArg f (cycSucc_eq_add_one i).symm)
    rwa [heq_fn]
  let C_sub : TopEdgeLabeling (Fin 5) K := C.pullback ⟨f, hx⟩
  let badFinset : Finset K := Finset.univ.image C_sub
  have hbad_le : (↑badFinset : Set K).ncard ≤ 10 := by
    rw [Set.ncard_coe_finset]
    have hle : badFinset.card ≤ (Finset.univ : Finset (⊤ : SimpleGraph (Fin 5)).edgeSet).card :=
      Finset.card_image_le
    have h10 : (Finset.univ : Finset (⊤ : SimpleGraph (Fin 5)).edgeSet).card = 10 := by
      rw [Finset.card_univ, card_edgeSet]
      decide
    omega
  have hmem_xx : ∀ {i j : Fin 5} (hij : i ≠ j),
      C.get (f i) (f j) (hx.ne hij) ∈ (↑badFinset : Set K) := fun {i j} hij ↦ by
    change C_sub ⟨s(i, j), hij⟩ ∈ (↑badFinset : Set K)
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem C_sub (Finset.mem_univ _))
  refine ⟨↑badFinset, ccyc, badFinset.finite_toSet, hbad_le, hccyc_inj, hmem_xx,
    fun i ↦ hmem_xx (by fin_cases i <;> decide),
    fun a b hab h ↦ get_congr_top C h _ rfl (congrArg f hab),
    fun a b hab h ↦ get_congr_swap_top C h _ (congrArg f hab) rfl⟩

private lemma p6c5_cross_bad {V K : Type*} {C : TopEdgeLabeling V K}
    (hfree : C.IsRainbowFree (pathGraph 6)) {x : Fin 5 → V} (hx : Function.Injective x)
    {bad : Set K} {ccyc : Fin 5 → K} (hccyc_inj : Function.Injective ccyc)
    (hccyc_bad : ∀ i : Fin 5, ccyc i ∈ bad)
    (hget_fwd : ∀ (a b : Fin 5), b = a + 1 → ∀ (h : x a ≠ x b), C.get (x a) (x b) h = ccyc a)
    {v : V} (hv : v ∉ Set.range x) (i : Fin 5) (hvi : v ≠ x i) :
    C.get v (x i) hvi ∈ bad := by
  have hinj := inj_vec_1_5 hx hv i
  have h01 : x i ≠ x (i + 1) := hx.ne (by fin_cases i <;> decide)
  have h12 : x (i + 1) ≠ x (i + 2) := hx.ne (by fin_cases i <;> decide)
  have h23 : x (i + 2) ≠ x (i + 3) := hx.ne (by fin_cases i <;> decide)
  have h34 : x (i + 3) ≠ x (i + 4) := hx.ne (by fin_cases i <;> decide)
  have hnot := path6_not_nodup hfree hinj hvi h01 h12 h23 h34
  rw [hget_fwd i (i + 1) rfl h01,
    hget_fwd (i + 1) (i + 2) (by fin_cases i <;> decide) h12,
    hget_fwd (i + 2) (i + 3) (by fin_cases i <;> decide) h23,
    hget_fwd (i + 3) (i + 4) (by fin_cases i <;> decide) h34] at hnot
  have hnd_tail : [ccyc i, ccyc (i + 1), ccyc (i + 2), ccyc (i + 3)].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, hccyc_inj.eq_iff]
    fin_cases i <;> decide
  rw [List.nodup_cons, not_and] at hnot
  have hmem_list : C.get v (x i) hvi ∈ [ccyc i, ccyc (i + 1), ccyc (i + 2), ccyc (i + 3)] := by
    by_contra hnmem
    exact hnot hnmem hnd_tail
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_list
  rcases hmem_list with hc | hc | hc | hc <;> rw [hc] <;> exact hccyc_bad _

private lemma p6c5_claim {V K : Type*} {C : TopEdgeLabeling V K}
    (hfree : C.IsRainbowFree (pathGraph 6)) {x : Fin 5 → V} (hx : Function.Injective x)
    {bad : Set K} {ccyc : Fin 5 → K} (hccyc_inj : Function.Injective ccyc)
    (hccyc_bad : ∀ i : Fin 5, ccyc i ∈ bad)
    (hget_fwd : ∀ (a b : Fin 5), b = a + 1 → ∀ (h : x a ≠ x b), C.get (x a) (x b) h = ccyc a)
    (hget_bwd : ∀ (a b : Fin 5), a = b + 1 → ∀ (h : x a ≠ x b), C.get (x a) (x b) h = ccyc b)
    {y z : V} (hy : y ∉ Set.range x) (hz : z ∉ Set.range x) (hyz : y ≠ z)
    (hnbad : C.get y z hyz ∉ bad) (i : Fin 5) :
    C.get y (x i) (fun h ↦ hy ⟨i, h.symm⟩) = ccyc (i + 2) := by
  have hyi : y ≠ x i := fun h ↦ hy ⟨i, h.symm⟩
  have hyi_bad : C.get y (x i) hyi ∈ bad :=
    p6c5_cross_bad hfree hx hccyc_inj hccyc_bad hget_fwd hy i hyi
  have hinj_fwd := inj_vec_2_4 hx hz hy hyz.symm
    (j₀ := i) (j₁ := i + 1) (j₂ := i + 2) (j₃ := i + 3)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have hf01 : x i ≠ x (i + 1) := hx.ne (by fin_cases i <;> decide)
  have hf12 : x (i + 1) ≠ x (i + 2) := hx.ne (by fin_cases i <;> decide)
  have hf23 : x (i + 2) ≠ x (i + 3) := hx.ne (by fin_cases i <;> decide)
  have hnot_fwd := path6_not_nodup hfree hinj_fwd hyz.symm hyi hf01 hf12 hf23
  rw [get_symm_top C hyz.symm hyz,
    hget_fwd i (i + 1) rfl hf01,
    hget_fwd (i + 1) (i + 2) (by fin_cases i <;> decide) hf12,
    hget_fwd (i + 2) (i + 3) (by fin_cases i <;> decide) hf23] at hnot_fwd
  have hmem_fwd : C.get y (x i) hyi ∈ [ccyc i, ccyc (i + 1), ccyc (i + 2)] := by
    by_contra hnmem
    apply hnot_fwd
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h ↦ hnbad (h ▸ hyi_bad), fun h ↦ hnbad (h ▸ hccyc_bad _),
        fun h ↦ hnbad (h ▸ hccyc_bad _), fun h ↦ hnbad (h ▸ hccyc_bad _)⟩
    · rw [List.nodup_cons]
      refine ⟨hnmem, ?_⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, hccyc_inj.eq_iff]
      fin_cases i <;> decide
  have hinj_bwd := inj_vec_2_4 hx hz hy hyz.symm
    (j₀ := i) (j₁ := i + 4) (j₂ := i + 3) (j₃ := i + 2)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have hb04 : x i ≠ x (i + 4) := hx.ne (by fin_cases i <;> decide)
  have hb43 : x (i + 4) ≠ x (i + 3) := hx.ne (by fin_cases i <;> decide)
  have hb32 : x (i + 3) ≠ x (i + 2) := hx.ne (by fin_cases i <;> decide)
  have hnot_bwd := path6_not_nodup hfree hinj_bwd hyz.symm hyi hb04 hb43 hb32
  rw [get_symm_top C hyz.symm hyz,
    hget_bwd i (i + 4) (by fin_cases i <;> decide) hb04,
    hget_bwd (i + 4) (i + 3) (by fin_cases i <;> decide) hb43,
    hget_bwd (i + 3) (i + 2) (by fin_cases i <;> decide) hb32] at hnot_bwd
  have hmem_bwd : C.get y (x i) hyi ∈ [ccyc (i + 4), ccyc (i + 3), ccyc (i + 2)] := by
    by_contra hnmem
    apply hnot_bwd
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h ↦ hnbad (h ▸ hyi_bad), fun h ↦ hnbad (h ▸ hccyc_bad _),
        fun h ↦ hnbad (h ▸ hccyc_bad _), fun h ↦ hnbad (h ▸ hccyc_bad _)⟩
    · rw [List.nodup_cons]
      refine ⟨hnmem, ?_⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, hccyc_inj.eq_iff]
      fin_cases i <;> decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_fwd hmem_bwd
  rcases hmem_fwd with h1 | h1 | h1
  · rcases hmem_bwd with h2 | h2 | h2
    · exact absurd (hccyc_inj (h1.symm.trans h2)) (by fin_cases i <;> decide)
    · exact absurd (hccyc_inj (h1.symm.trans h2)) (by fin_cases i <;> decide)
    · exact h2
  · rcases hmem_bwd with h2 | h2 | h2
    · exact absurd (hccyc_inj (h1.symm.trans h2)) (by fin_cases i <;> decide)
    · exact absurd (hccyc_inj (h1.symm.trans h2)) (by fin_cases i <;> decide)
    · exact h2
  · exact h1

/-- In the rainbow-forbidden preorder, $P_6 \le C_5$. -/
theorem rainbowPreorder_pathGraph_six_cycleGraph_five :
    RainbowPreorder (pathGraph 6) (cycleGraph 5) := by
  refine ⟨14, by omega, fun V _ C hcnt hfree f hf ↦ ?_⟩
  obtain ⟨bad, ccyc, hbad_fin, hbad_le, hccyc_inj, hmem_bad_xx, hccyc_bad,
    hget_fwd, hget_bwd⟩ := exists_c5_setup C hf
  have hx : Function.Injective f := f.injective
  have hU_bad : ∀ {u v : V} (huv : u ≠ v),
      (u ∈ Set.range f ∨ v ∈ Set.range f) → C.get u v huv ∈ bad := by
    intro u v huv hor
    by_cases hu : u ∈ Set.range f <;> by_cases hv : v ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      exact hmem_bad_xx (fun hij ↦ huv (congrArg f hij))
    · obtain ⟨i, rfl⟩ := hu
      rw [get_symm_top C huv huv.symm]
      exact p6c5_cross_bad hfree hx hccyc_inj hccyc_bad hget_fwd hv i huv.symm
    · obtain ⟨i, rfl⟩ := hv
      exact p6c5_cross_bad hfree hx hccyc_inj hccyc_bad hget_fwd hu i huv
    · exact False.elim (hor.elim hu hv)
  obtain ⟨y₀, y₁, y₂, y₃, h01, h02, _, h12, _, h23, hy₀, hy₁, hy₂, _,
    hne01_12, _, _, ha₁_nbad, hnot_both⟩ :=
    exists_rainbow_path4_outside_of_colorCount C (Set.range f) bad hbad_fin (by omega) hU_bad
  have hy₂_col : ∀ i : Fin 5, C.get y₂ (f i) (fun h ↦ hy₂ ⟨i, h.symm⟩) = ccyc (i + 2) := by
    by_cases ha₂_bad : C.get y₁ y₂ h12 ∈ bad
    · have ha₃_nbad : C.get y₂ y₃ h23 ∉ bad := fun h ↦ hnot_both ⟨ha₂_bad, h⟩
      exact p6c5_claim hfree hx hccyc_inj hccyc_bad hget_fwd hget_bwd hy₂ ‹_› h23 ha₃_nbad
    · rw [get_symm_top C h12 h12.symm] at ha₂_bad
      exact p6c5_claim hfree hx hccyc_inj hccyc_bad hget_fwd hget_bwd hy₂ hy₁ h12.symm ha₂_bad
  have hy2_x0 : y₂ ≠ f 0 := fun h ↦ hy₂ ⟨0, h.symm⟩
  have hy2_x3 : y₂ ≠ f 3 := fun h ↦ hy₂ ⟨3, h.symm⟩
  have hx01 : f 0 ≠ f 1 := hx.ne (by decide)
  have hx12 : f 1 ≠ f 2 := hx.ne (by decide)
  have hx04 : f 0 ≠ f 4 := hx.ne (by decide)
  have hx43 : f 4 ≠ f 3 := hx.ne (by decide)
  have hx34 : f 3 ≠ f 4 := hx.ne (by decide)
  have hx40 : f 4 ≠ f 0 := hx.ne (by decide)
  have h02_eq : (0 : Fin 5) + 2 = 2 := rfl
  have h32_eq : (3 : Fin 5) + 2 = 0 := rfl
  -- Path Q₂ = y₀ - y₁ - y₂ - f 0 - f 1 - f 2 forces C(y₁, y₂) ∈ [ccyc 2, ccyc 0, ccyc 1]
  have hinj_Q2 := inj_vec_3_3 hx hy₀ hy₁ hy₂ h01 h02 h12
    (j₀ := 0) (j₁ := 1) (j₂ := 2) (by decide) (by decide) (by decide)
  have hnot_Q2 := path6_not_nodup hfree hinj_Q2 h01 h12 hy2_x0 hx01 hx12
  rw [hy₂_col 0, h02_eq, hget_fwd 0 1 rfl hx01, hget_fwd 1 2 rfl hx12] at hnot_Q2
  have ha2_mem1 : C.get y₁ y₂ h12 ∈ [ccyc 2, ccyc 0, ccyc 1] := by
    by_contra hnmem
    apply hnot_Q2
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hne01_12, fun h ↦ ha₁_nbad (h ▸ hccyc_bad 2),
        fun h ↦ ha₁_nbad (h ▸ hccyc_bad 0), fun h ↦ ha₁_nbad (h ▸ hccyc_bad 1)⟩
    · rw [List.nodup_cons]
      refine ⟨hnmem, ?_⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, hccyc_inj.eq_iff]
      decide
  -- Path Q₂' = y₀ - y₁ - y₂ - f 0 - f 4 - f 3 forces C(y₁, y₂) ∈ [ccyc 2, ccyc 4, ccyc 3]
  have hinj_Q2' := inj_vec_3_3 hx hy₀ hy₁ hy₂ h01 h02 h12
    (j₀ := 0) (j₁ := 4) (j₂ := 3) (by decide) (by decide) (by decide)
  have hnot_Q2' := path6_not_nodup hfree hinj_Q2' h01 h12 hy2_x0 hx04 hx43
  rw [hy₂_col 0, h02_eq, hget_bwd 0 4 rfl hx04, hget_bwd 4 3 rfl hx43] at hnot_Q2'
  have ha2_mem2 : C.get y₁ y₂ h12 ∈ [ccyc 2, ccyc 4, ccyc 3] := by
    by_contra hnmem
    apply hnot_Q2'
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hne01_12, fun h ↦ ha₁_nbad (h ▸ hccyc_bad 2),
        fun h ↦ ha₁_nbad (h ▸ hccyc_bad 4), fun h ↦ ha₁_nbad (h ▸ hccyc_bad 3)⟩
    · rw [List.nodup_cons]
      refine ⟨hnmem, ?_⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, hccyc_inj.eq_iff]
      decide
  have ha2_eq : C.get y₁ y₂ h12 = ccyc 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha2_mem1 ha2_mem2
    rcases ha2_mem1 with h1 | h1 | h1
    · exact h1
    · rcases ha2_mem2 with h2 | h2 | h2
      · exact h2
      · exact absurd (hccyc_inj (h1.symm.trans h2)) (by decide)
      · exact absurd (hccyc_inj (h1.symm.trans h2)) (by decide)
    · rcases ha2_mem2 with h2 | h2 | h2
      · exact h2
      · exact absurd (hccyc_inj (h1.symm.trans h2)) (by decide)
      · exact absurd (hccyc_inj (h1.symm.trans h2)) (by decide)
  -- Path Q₃ = y₀ - y₁ - y₂ - f 3 - f 4 - f 0 has colors [a₁, ccyc 2, ccyc 0, ccyc 3, ccyc 4]
  have hinj_Q3 := inj_vec_3_3 hx hy₀ hy₁ hy₂ h01 h02 h12
    (j₀ := 3) (j₁ := 4) (j₂ := 0) (by decide) (by decide) (by decide)
  have hnot_Q3 := path6_not_nodup hfree hinj_Q3 h01 h12 hy2_x3 hx34 hx40
  rw [ha2_eq, hy₂_col 3, h32_eq, hget_fwd 3 4 rfl hx34, hget_fwd 4 0 rfl hx40] at hnot_Q3
  apply hnot_Q3
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h ↦ ha₁_nbad (h ▸ hccyc_bad 2), fun h ↦ ha₁_nbad (h ▸ hccyc_bad 0),
      fun h ↦ ha₁_nbad (h ▸ hccyc_bad 3), fun h ↦ ha₁_nbad (h ▸ hccyc_bad 4)⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, hccyc_inj.eq_iff]
    decide

end Papers.arxiv_2502_00667
