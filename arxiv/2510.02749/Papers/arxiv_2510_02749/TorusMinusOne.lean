module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Vesna Iršič Chenoweth,
   Sandi Klavžar, Gang Zhang, "On $d$-distance $p$-packing domination number in strong
   products", arXiv:2510.02749, https://arxiv.org/abs/2510.02749. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PackingDomination
public import PaperLib.Combinatorics.SimpleGraph.StrongProduct.Metric
public import Papers.arxiv_2510_02749.Preliminaries

/-!
# Strict Submultiplicativity for Strong Toruses

Formalization of Theorem 5.3 in Section 5 of
Bujtás, Iršič Chenoweth, Klavžar, and Zhang, *"On $d$-distance $p$-packing domination number in
strong products"* (`arXiv:2510.02749`).

For integers $d \ge 1$, $p \le d$, $m \ge 2d + 2$, and $n \ge 4d + 3$ with
$m \bmod (2d + 1), n \bmod (2d + 1) \in [1, d]$, constructing an explicit $d$-distance $d$-packing
dominating set of size $(m_1 + 1)(n_1 + 1) - 1$ on $C_m \boxtimes C_n$ (where
$m_1 = \lfloor m / (2d + 1) \rfloor$ and $n_1 = \lfloor n / (2d + 1) \rfloor$) yields the strict
improvement $\gamma_d^p(C_m \boxtimes C_n) \le \gamma_d^p(C_m)\gamma_d^p(C_n) - 1$.

## Main declarations

- `Papers.arxiv_2510_02749.theorem_5_3`: strict submultiplicative improvement
  $\gamma_d^p(C_m \boxtimes C_n) \le \gamma_d^p(C_m)\gamma_d^p(C_n) - 1$ under $1 \le d$,
  $p \le d$, $m \ge 2d + 2$, $n \ge 4d + 3$, and $m \bmod (2d + 1), n \bmod (2d + 1) \in [1, d]$.

## Source correspondence

- `\label{thm:torus-minus-1}` (Theorem 5.3, `submit.tex`):
  `Papers.arxiv_2510_02749.theorem_5_3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_02749

open SimpleGraph
open PaperLib.SimpleGraph (edist_strongProd)

/-! ### Cycle Metric and Arithmetic Helpers -/

section Helpers

private lemma div_eq_of_mul_le_of_lt {a b q : ℕ} (hb : 0 < b)
    (hlo : q * b ≤ a) (hhi : a < (q + 1) * b) : a / b = q := by
  rw [Nat.mul_comm] at hhi
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hhi))
    ((Nat.le_div_iff_mul_le hb).mpr hlo)

private lemma mul_add_le_mul_of_lt {a b c : ℕ} (h : a < b) : a * c + c ≤ b * c := by
  rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right c h

private lemma sub_one_mul_add {k c : ℕ} (hk : 1 ≤ k) : (k - 1) * c + c = k * c := by
  zify [hk]; ring

private lemma add_one_le_cycleDist_of_lt {M d : ℕ} {u v : Fin M}
    (hab : u.val + (d + 1) ≤ v.val) (hba : v.val + (d + 1) ≤ u.val + M) :
    d + 1 ≤ cycleDist M u v := by
  have hu := u.isLt; have hv := v.isLt
  have hlt : u < v := Fin.lt_def.mpr (by omega)
  rw [cycleDist_def, Fin.coe_sub_iff_le.mpr hlt.le, Fin.coe_sub_iff_lt.mpr hlt]
  exact le_min (by omega) (by omega)

private lemma cycleDist_le_of_abs_le {M d : ℕ} {u v : Fin M}
    (h1 : u.val ≤ v.val + d) (h2 : v.val ≤ u.val + d) :
    cycleDist M u v ≤ d := by
  rcases le_total u.val v.val with hab | hba
  · refine (min_le_left _ _).trans ?_
    rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr hab)]; omega
  · refine (min_le_right _ _).trans ?_
    rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr hba)]; omega

private lemma cycleDist_le_of_wrap_le {M d : ℕ} {u v : Fin M}
    (hab : v.val < u.val) (hwrap : v.val + M ≤ u.val + d) :
    cycleDist M u v ≤ d := by
  refine (min_le_left _ _).trans ?_
  rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hab)]; omega

private lemma edist_strongProd_cycleGraph_dom {m n d : ℕ} {u v : Fin m × Fin n}
    (h1 : cycleDist m u.1 v.1 ≤ d) (h2 : cycleDist n u.2 v.2 ≤ d) :
    (cycleGraph m ⊠ cycleGraph n).edist u v ≤ d := by
  rw [edist_strongProd, max_le_iff, edist_cycleGraph, edist_cycleGraph, Nat.cast_le, Nat.cast_le]
  exact ⟨h1, h2⟩

private lemma edist_strongProd_cycleGraph_pack_left {m n p : ℕ} {u v : Fin m × Fin n}
    (h1 : p + 1 ≤ cycleDist m u.1 v.1) :
    ((p + 1 : ℕ) : ℕ∞) ≤ (cycleGraph m ⊠ cycleGraph n).edist u v := by
  rw [edist_strongProd, edist_cycleGraph, edist_cycleGraph, ← Nat.mono_cast.map_max, Nat.cast_le]
  exact le_max_of_le_left h1

private lemma edist_strongProd_cycleGraph_pack_right {m n p : ℕ} {u v : Fin m × Fin n}
    (h2 : p + 1 ≤ cycleDist n u.2 v.2) :
    ((p + 1 : ℕ) : ℕ∞) ≤ (cycleGraph m ⊠ cycleGraph n).edist u v := by
  rw [edist_strongProd, edist_cycleGraph, edist_cycleGraph, ← Nat.mono_cast.map_max, Nat.cast_le]
  exact le_max_of_le_right h2

end Helpers

/-! ### Theorem 5.3 (`thm:torus-minus-1`) -/

section Theorem53

private lemma packingDomNum_cycleGraph_mod_eq {m d p : ℕ} (hd : 1 ≤ d) (hpd : p ≤ d)
    (hm : 2 * d + 2 ≤ m) (hm_mod : 1 ≤ m % (2 * d + 1) ∧ m % (2 * d + 1) ≤ d) :
    (cycleGraph m).packingDomNum d p = ((m / (2 * d + 1) + 1 : ℕ) : ℕ∞) := by
  set m₁ := m / (2 * d + 1); set q := m % (2 * d + 1)
  have hm_div : m₁ * (2 * d + 1) + q = m := by
    have h := Nat.div_add_mod m (2 * d + 1); rw [Nat.mul_comm] at h; exact h
  have hm₁_pos : 1 ≤ m₁ := by
    by_contra hlt; have hm₁_0 : m₁ = 0 := Nat.lt_one_iff.mp (not_le.mp hlt)
    rw [hm₁_0, zero_mul, zero_add] at hm_div; omega
  have hqm_eq : (m + 2 * d) / (2 * d + 1) = m₁ + 1 :=
    div_eq_of_mul_le_of_lt (by omega) (by rw [Nat.add_mul, one_mul]; omega)
      (by rw [Nat.add_mul, Nat.add_mul, one_mul]; omega)
  have hcond_d : (m₁ + 1) * (d + 1) ≤ m := by
    have h1 : (m₁ + 1) * (d + 1) + (m₁ - 1) * d = m₁ * (2 * d + 1) + 1 := by
      zify [hm₁_pos]; ring
    omega
  have hcond_p : (m₁ + 1) * (p + 1) ≤ m :=
    (Nat.mul_le_mul_left (m₁ + 1) (Nat.succ_le_succ hpd)).trans hcond_d
  rw [theorem_2_4_nat m d p (by omega) (by omega) hm, hqm_eq,
    ite_eq_left_iff.mpr fun h ↦ absurd hcond_p h]

private lemma theorem_5_3_diag (m n d : ℕ) (hd : 1 ≤ d)
    (hm : 2 * d + 2 ≤ m) (hn : 4 * d + 3 ≤ n)
    (hm_mod : 1 ≤ m % (2 * d + 1) ∧ m % (2 * d + 1) ≤ d)
    (hn_mod : 1 ≤ n % (2 * d + 1) ∧ n % (2 * d + 1) ≤ d) :
    (cycleGraph m ⊠ cycleGraph n).packingDomNum d d ≤
      (cycleGraph m).packingDomNum d d * (cycleGraph n).packingDomNum d d - 1 := by
  set m₁ := m / (2 * d + 1); set q := m % (2 * d + 1)
  set n₁ := n / (2 * d + 1); set r := n % (2 * d + 1)
  have hq_pos : 1 ≤ q := hm_mod.1; have hq_le : q ≤ d := hm_mod.2
  have hr_pos : 1 ≤ r := hn_mod.1; have hr_le : r ≤ d := hn_mod.2
  have hm_div : m₁ * (2 * d + 1) + q = m := by
    have h := Nat.div_add_mod m (2 * d + 1); rw [Nat.mul_comm] at h; exact h
  have hn_div : n₁ * (2 * d + 1) + r = n := by
    have h := Nat.div_add_mod n (2 * d + 1); rw [Nat.mul_comm] at h; exact h
  have hm₁_pos : 1 ≤ m₁ := by
    by_contra hlt; have hm₁_0 : m₁ = 0 := Nat.lt_one_iff.mp (not_le.mp hlt)
    rw [hm₁_0, zero_mul, zero_add] at hm_div; omega
  have hn₁_ge : 2 ≤ n₁ := by
    by_contra hlt
    have hmul : n₁ * (2 * d + 1) ≤ 1 * (2 * d + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hm₁D_ge : 2 * d + 1 ≤ m₁ * (2 * d + 1) := by
    have hmul := Nat.mul_le_mul_right (2 * d + 1) hm₁_pos; omega
  have hn₁D_ge : 4 * d + 2 ≤ n₁ * (2 * d + 1) := by
    have hmul := Nat.mul_le_mul_right (2 * d + 1) hn₁_ge; omega
  have hm1_sub : (m₁ - 1) * (2 * d + 1) + (2 * d + 1) = m₁ * (2 * d + 1) :=
    sub_one_mul_add hm₁_pos
  have hn1_sub : (n₁ - 1) * (2 * d + 1) + (2 * d + 1) = n₁ * (2 * d + 1) :=
    sub_one_mul_add (by omega)
  let z : ℕ × ℕ → Fin m × Fin n := fun ij ↦
    (⟨(ij.1 * (2 * d + 1) + d) % m, Nat.mod_lt _ (by omega)⟩,
     ⟨(ij.2 * (2 * d + 1) + d) % n, Nat.mod_lt _ (by omega)⟩)
  let a : ℕ → Fin m × Fin n := fun i ↦
    (⟨(i * (2 * d + 1)) % m, Nat.mod_lt _ (by omega)⟩, ⟨n - 1, by omega⟩)
  let b : ℕ → Fin m × Fin n := fun j ↦
    (⟨m - 1, by omega⟩, ⟨((j + 1) * (2 * d + 1) - 1) % n, Nat.mod_lt _ (by omega)⟩)
  let zStar : Fin m × Fin n :=
    (⟨m₁ * (2 * d + 1) - d - 1, by omega⟩, ⟨n₁ * (2 * d + 1) - d - 2, by omega⟩)
  let cStar : Fin m × Fin n :=
    (⟨m₁ * (2 * d + 1) + q - d - 1, by omega⟩, ⟨n₁ * (2 * d + 1) - 1, by omega⟩)
  have hz1 : ∀ i j, i < m₁ → (z (i, j)).1.val = i * (2 * d + 1) + d := fun i _ hi ↦
    Nat.mod_eq_of_lt (calc i * (2 * d + 1) + d
        < i * (2 * d + 1) + (2 * d + 1) := by omega
      _ ≤ m₁ * (2 * d + 1) := mul_add_le_mul_of_lt hi
      _ ≤ m := by omega)
  have hz2 : ∀ i j, j < n₁ → (z (i, j)).2.val = j * (2 * d + 1) + d := fun _ j hj ↦
    Nat.mod_eq_of_lt (calc j * (2 * d + 1) + d
        < j * (2 * d + 1) + (2 * d + 1) := by omega
      _ ≤ n₁ * (2 * d + 1) := mul_add_le_mul_of_lt hj
      _ ≤ n := by omega)
  have ha1 : ∀ i, i < m₁ → (a i).1.val = i * (2 * d + 1) := fun i hi ↦
    Nat.mod_eq_of_lt (calc i * (2 * d + 1)
        < i * (2 * d + 1) + (2 * d + 1) := by omega
      _ ≤ m₁ * (2 * d + 1) := mul_add_le_mul_of_lt hi
      _ ≤ m := by omega)
  have hb2 : ∀ j, j < n₁ - 1 → (b j).2.val = (j + 1) * (2 * d + 1) - 1 := fun j hj ↦
    Nat.mod_eq_of_lt (by
      have h1 : (j + 1) * (2 * d + 1) ≤ n₁ * (2 * d + 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 : 1 ≤ (j + 1) * (2 * d + 1) := Nat.mul_pos (by omega) (by omega)
      omega)
  let Zidx : Finset (ℕ × ℕ) :=
    (Finset.range m₁ ×ˢ Finset.range n₁).erase (m₁ - 1, n₁ - 1)
  let S : Finset (Fin m × Fin n) :=
    Zidx.image z ∪ (Finset.range m₁).image a ∪
      (Finset.range (n₁ - 1)).image b ∪ {zStar, cStar}
  have hScard : S.card ≤ (m₁ + 1) * (n₁ + 1) - 1 := by
    have hZidx : Zidx.card = m₁ * n₁ - 1 := by
      have hmem : (m₁ - 1, n₁ - 1) ∈ Finset.range m₁ ×ˢ Finset.range n₁ :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      rw [Finset.card_erase_of_mem hmem, Finset.card_product,
        Finset.card_range, Finset.card_range]
    have hZ : (Zidx.image z).card ≤ m₁ * n₁ - 1 := Finset.card_image_le.trans_eq hZidx
    have hA : ((Finset.range m₁).image a).card ≤ m₁ :=
      Finset.card_image_le.trans_eq (Finset.card_range m₁)
    have hB : ((Finset.range (n₁ - 1)).image b).card ≤ n₁ - 1 :=
      Finset.card_image_le.trans_eq (Finset.card_range (n₁ - 1))
    have h4 : ({zStar, cStar} : Finset (Fin m × Fin n)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    have hsum : S.card ≤ (m₁ * n₁ - 1) + m₁ + (n₁ - 1) + 2 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add
          ((Finset.card_union_le _ _).trans (Nat.add_le_add hZ hA)) hB)) h4)
    have hprod : (m₁ + 1) * (n₁ + 1) = m₁ * n₁ + m₁ + n₁ + 1 := by ring
    have hmn_pos : 1 ≤ m₁ * n₁ := Nat.mul_pos hm₁_pos (by omega)
    generalize S.card = sc at hsum ⊢
    omega
  have hz_mem : ∀ i j, i < m₁ → j < n₁ → (i, j) ≠ (m₁ - 1, n₁ - 1) → z (i, j) ∈ S :=
    fun i j hi hj hne ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem z (Finset.mem_erase.mpr
        ⟨hne, Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩⟩))))
  have ha_mem : ∀ i, i < m₁ → a i ∈ S := fun i hi ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem a (Finset.mem_range.mpr hi))))
  have hb_mem : ∀ j, j < n₁ - 1 → b j ∈ S := fun j hj ↦
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem b (Finset.mem_range.mpr hj)))
  have hzStar_mem : zStar ∈ S := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hcStar_mem : cStar ∈ S :=
    Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hdom :
      (cycleGraph m ⊠ cycleGraph n).IsDistDominatingSet d (S : Set (Fin m × Fin n)) := by
    rintro ⟨x, y⟩
    have hdom_abs : ∀ {u : Fin m × Fin n},
        x.val ≤ u.1.val + d → u.1.val ≤ x.val + d →
        y.val ≤ u.2.val + d → u.2.val ≤ y.val + d →
        (cycleGraph m ⊠ cycleGraph n).edist (x, y) u ≤ d :=
      fun h1 h2 h3 h4 ↦ edist_strongProd_cycleGraph_dom
        (cycleDist_le_of_abs_le h1 h2) (cycleDist_le_of_abs_le h3 h4)
    by_cases hy_low : y.val < n₁ * (2 * d + 1) - 1
    · by_cases hx_low : x.val < m₁ * (2 * d + 1)
      · set i := x.val / (2 * d + 1); set j := y.val / (2 * d + 1)
        have hx_div : i * (2 * d + 1) + x.val % (2 * d + 1) = x.val := by
          have h := Nat.div_add_mod x.val (2 * d + 1); rw [Nat.mul_comm] at h; exact h
        have hy_div : j * (2 * d + 1) + y.val % (2 * d + 1) = y.val := by
          have h := Nat.div_add_mod y.val (2 * d + 1); rw [Nat.mul_comm] at h; exact h
        have hx_mod : x.val % (2 * d + 1) ≤ 2 * d := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
        have hy_mod : y.val % (2 * d + 1) ≤ 2 * d := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
        have hi_lt : i < m₁ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx_low)
        have hj_lt : j < n₁ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        by_cases hij : (i, j) = (m₁ - 1, n₁ - 1)
        · obtain ⟨hi_eq, hj_eq⟩ := Prod.mk.inj hij
          rw [hi_eq] at hx_div; rw [hj_eq] at hy_div
          exact ⟨zStar, Finset.mem_coe.mpr hzStar_mem, hdom_abs
            (by dsimp [zStar]; omega) (by dsimp [zStar]; omega)
            (by dsimp [zStar]; omega) (by dsimp [zStar]; omega)⟩
        · have h1 := hz1 i j hi_lt; have h2 := hz2 i j hj_lt
          exact ⟨z (i, j), Finset.mem_coe.mpr (hz_mem i j hi_lt hj_lt hij), hdom_abs
            (by omega) (by omega) (by omega) (by omega)⟩
      · by_cases hy_small : y.val < d
        · refine ⟨a 0, Finset.mem_coe.mpr (ha_mem 0 hm₁_pos), ?_⟩
          have ha0_1 : (a 0).1.val = 0 := by rw [ha1 0 hm₁_pos, zero_mul]
          have ha0_2 : (a 0).2.val = n - 1 := rfl
          refine edist_strongProd_cycleGraph_dom ?_ ?_
          · dsimp only
            exact cycleDist_le_of_wrap_le (by rw [ha0_1]; omega) (by rw [ha0_1]; omega)
          · dsimp only
            exact (cycleDist_comm _ _).trans_le
              (cycleDist_le_of_wrap_le (by rw [ha0_2]; omega) (by rw [ha0_2]; omega))
        · by_cases hy_mid : y.val ≤ n₁ * (2 * d + 1) - d - 2
          · set j := (y.val - d) / (2 * d + 1)
            have hy_div : j * (2 * d + 1) + (y.val - d) % (2 * d + 1) = y.val - d := by
              have h := Nat.div_add_mod (y.val - d) (2 * d + 1); rw [Nat.mul_comm] at h; exact h
            have hy_mod : (y.val - d) % (2 * d + 1) ≤ 2 * d :=
              Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
            have hj_lt : j < n₁ - 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
            have h2 := hb2 j hj_lt; rw [Nat.add_one_mul j (2 * d + 1)] at h2
            exact ⟨b j, Finset.mem_coe.mpr (hb_mem j hj_lt), hdom_abs
              (by dsimp [b]; omega) (by dsimp [b]; omega) (by omega) (by omega)⟩
          · exact ⟨cStar, Finset.mem_coe.mpr hcStar_mem, hdom_abs
              (by dsimp [cStar]; omega) (by dsimp [cStar]; omega)
              (by dsimp [cStar]; omega) (by dsimp [cStar]; omega)⟩
    · by_cases hx_left : x.val < m₁ * (2 * d + 1) - d
      · set i := x.val / (2 * d + 1); set s := x.val % (2 * d + 1)
        have hx_div : i * (2 * d + 1) + s = x.val := by
          have h := Nat.div_add_mod x.val (2 * d + 1); rw [Nat.mul_comm] at h; exact h
        have hs_lt : s < 2 * d + 1 := Nat.mod_lt _ (by omega)
        have hi_lt : i < m₁ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        by_cases hs_le : s ≤ d
        · have h1 := ha1 i hi_lt
          exact ⟨a i, Finset.mem_coe.mpr (ha_mem i hi_lt), hdom_abs
            (by omega) (by omega) (by dsimp [a]; omega) (by dsimp [a]; omega)⟩
        · have hi1_lt : i + 1 < m₁ := Nat.lt_of_le_of_ne hi_lt fun hieq ↦ by
            rw [← hieq, Nat.add_one_mul] at hx_left; omega
          have h1 := ha1 (i + 1) hi1_lt; rw [Nat.add_one_mul i (2 * d + 1)] at h1
          exact ⟨a (i + 1), Finset.mem_coe.mpr (ha_mem (i + 1) hi1_lt), hdom_abs
            (by omega) (by omega) (by dsimp [a]; omega) (by dsimp [a]; omega)⟩
      · exact ⟨cStar, Finset.mem_coe.mpr hcStar_mem, hdom_abs
          (by dsimp [cStar]; omega) (by dsimp [cStar]; omega)
          (by dsimp [cStar]; omega) (by dsimp [cStar]; omega)⟩
  have hpack : (cycleGraph m ⊠ cycleGraph n).IsPacking d (S : Set (Fin m × Fin n)) := by
    rw [isPacking_iff]
    have hpack_left : ∀ {u v : Fin m × Fin n},
        u.1.val + (d + 1) ≤ v.1.val → v.1.val + (d + 1) ≤ u.1.val + m →
        ((d + 1 : ℕ) : ℕ∞) ≤ (cycleGraph m ⊠ cycleGraph n).edist u v :=
      fun h1 h2 ↦ edist_strongProd_cycleGraph_pack_left (add_one_le_cycleDist_of_lt h1 h2)
    have hpack_right : ∀ {u v : Fin m × Fin n},
        u.2.val + (d + 1) ≤ v.2.val → v.2.val + (d + 1) ≤ u.2.val + n →
        ((d + 1 : ℕ) : ℕ∞) ≤ (cycleGraph m ⊠ cycleGraph n).edist u v :=
      fun h1 h2 ↦ edist_strongProd_cycleGraph_pack_right (add_one_le_cycleDist_of_lt h1 h2)
    have hmem_elim : ∀ u : Fin m × Fin n, u ∈ S →
        (∃ i j, i < m₁ ∧ j < n₁ ∧ (i, j) ≠ (m₁ - 1, n₁ - 1) ∧ u = z (i, j)) ∨
        (∃ i, i < m₁ ∧ u = a i) ∨
        (∃ j, j < n₁ - 1 ∧ u = b j) ∨ u = zStar ∨ u = cStar := by
      intro u hu
      rcases Finset.mem_union.mp hu with hZAB | hZC
      · rcases Finset.mem_union.mp hZAB with hZA | hB
        · rcases Finset.mem_union.mp hZA with hZ | hA
          · obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hZ
            rw [Finset.mem_erase, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
            exact Or.inl ⟨i, j, hij.2.1, hij.2.2, hij.1, rfl⟩
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
            exact Or.inr (Or.inl ⟨i, Finset.mem_range.mp hi, rfl⟩)
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB
          exact Or.inr (Or.inr (Or.inl ⟨j, Finset.mem_range.mp hj, rfl⟩))
      · rcases Finset.mem_insert.mp hZC with rfl | hc
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · rw [Finset.mem_singleton] at hc; subst hc; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    have hZZ : ∀ i₁ j₁, i₁ < m₁ → j₁ < n₁ → ∀ i₂ j₂, i₂ < m₁ → j₂ < n₁ →
        z (i₁, j₁) ≠ z (i₂, j₂) →
        ((d + 1 : ℕ) : ℕ∞) ≤
          (cycleGraph m ⊠ cycleGraph n).edist (z (i₁, j₁)) (z (i₂, j₂)) := by
      intro i₁ j₁ hi₁ hj₁ i₂ j₂ hi₂ hj₂ hne
      by_cases hi_eq : i₁ = i₂
      · have hj_ne : j₁ ≠ j₂ := fun hj_eq ↦ hne (by rw [hi_eq, hj_eq])
        have h2a := hz2 i₁ j₁ hj₁; have h2b := hz2 i₂ j₂ hj₂
        rcases lt_or_gt_of_ne hj_ne with hj_lt | hj_gt
        · have hm1 := mul_add_le_mul_of_lt (c := 2 * d + 1) hj_lt
          have hm2 := mul_add_le_mul_of_lt (c := 2 * d + 1) hj₂
          exact hpack_right (by omega) (by omega)
        · rw [SimpleGraph.edist_comm]
          have hm1 := mul_add_le_mul_of_lt (c := 2 * d + 1) hj_gt
          have hm2 := mul_add_le_mul_of_lt (c := 2 * d + 1) hj₁
          exact hpack_right (by omega) (by omega)
      · have h1a := hz1 i₁ j₁ hi₁; have h1b := hz1 i₂ j₂ hi₂
        rcases lt_or_gt_of_ne hi_eq with hi_lt | hi_gt
        · have hm1 := mul_add_le_mul_of_lt (c := 2 * d + 1) hi_lt
          have hm2 := mul_add_le_mul_of_lt (c := 2 * d + 1) hi₂
          exact hpack_left (by omega) (by omega)
        · rw [SimpleGraph.edist_comm]
          have hm1 := mul_add_le_mul_of_lt (c := 2 * d + 1) hi_gt
          have hm2 := mul_add_le_mul_of_lt (c := 2 * d + 1) hi₁
          exact hpack_left (by omega) (by omega)
    have hAA : ∀ i₁, i₁ < m₁ → ∀ i₂, i₂ < m₁ → a i₁ ≠ a i₂ →
        ((d + 1 : ℕ) : ℕ∞) ≤ (cycleGraph m ⊠ cycleGraph n).edist (a i₁) (a i₂) := by
      intro i₁ hi₁ i₂ hi₂ hne
      have hi_ne : i₁ ≠ i₂ := fun heq ↦ hne (by rw [heq])
      have h1a := ha1 i₁ hi₁; have h1b := ha1 i₂ hi₂
      rcases lt_or_gt_of_ne hi_ne with hi_lt | hi_gt
      · have hm1 := mul_add_le_mul_of_lt (c := 2 * d + 1) hi_lt
        have hm2 := mul_add_le_mul_of_lt (c := 2 * d + 1) hi₂
        exact hpack_left (by omega) (by omega)
      · rw [SimpleGraph.edist_comm]
        have hm1 := mul_add_le_mul_of_lt (c := 2 * d + 1) hi_gt
        have hm2 := mul_add_le_mul_of_lt (c := 2 * d + 1) hi₁
        exact hpack_left (by omega) (by omega)
    have hBB : ∀ j₁, j₁ < n₁ - 1 → ∀ j₂, j₂ < n₁ - 1 → b j₁ ≠ b j₂ →
        ((d + 1 : ℕ) : ℕ∞) ≤ (cycleGraph m ⊠ cycleGraph n).edist (b j₁) (b j₂) := by
      intro j₁ hj₁ j₂ hj₂ hne
      have hj_ne : j₁ ≠ j₂ := fun heq ↦ hne (by rw [heq])
      have h2a := hb2 j₁ hj₁; have h2b := hb2 j₂ hj₂
      rcases lt_or_gt_of_ne hj_ne with hj_lt | hj_gt
      · have hm1 : (j₁ + 1) * (2 * d + 1) + (2 * d + 1) ≤ (j₂ + 1) * (2 * d + 1) := by
          rw [← Nat.add_one_mul (j₁ + 1)]; exact Nat.mul_le_mul_right _ (by omega)
        have hm2 : (j₂ + 1) * (2 * d + 1) ≤ (n₁ - 1) * (2 * d + 1) := Nat.mul_le_mul_right _ hj₂
        exact hpack_right (by omega) (by omega)
      · rw [SimpleGraph.edist_comm]
        have hm1 : (j₂ + 1) * (2 * d + 1) + (2 * d + 1) ≤ (j₁ + 1) * (2 * d + 1) := by
          rw [← Nat.add_one_mul (j₂ + 1)]; exact Nat.mul_le_mul_right _ (by omega)
        have hm2 : (j₁ + 1) * (2 * d + 1) ≤ (n₁ - 1) * (2 * d + 1) := Nat.mul_le_mul_right _ hj₁
        exact hpack_right (by omega) (by omega)
    have hZA : ∀ i₁ j₁, i₁ < m₁ → j₁ < n₁ → ∀ i₂, i₂ < m₁ →
        ((d + 1 : ℕ) : ℕ∞) ≤ (cycleGraph m ⊠ cycleGraph n).edist (z (i₁, j₁)) (a i₂) := by
      intro i₁ j₁ hi₁ hj₁ i₂ hi₂
      have h2 := hz2 i₁ j₁ hj₁; have hj_mul := mul_add_le_mul_of_lt (c := 2 * d + 1) hj₁
      exact hpack_right (by dsimp [a]; omega) (by dsimp [a]; omega)
    have hZB : ∀ i₁ j₁, i₁ < m₁ → j₁ < n₁ → ∀ j₂, j₂ < n₁ - 1 →
        ((d + 1 : ℕ) : ℕ∞) ≤ (cycleGraph m ⊠ cycleGraph n).edist (z (i₁, j₁)) (b j₂) := by
      intro i₁ j₁ hi₁ hj₁ j₂ hj₂
      have h1 := hz1 i₁ j₁ hi₁; have hi_mul := mul_add_le_mul_of_lt (c := 2 * d + 1) hi₁
      exact hpack_left (by dsimp [b]; omega) (by dsimp [b]; omega)
    have hZCorner : ∀ (w : Fin m × Fin n),
        m₁ * (2 * d + 1) - d - 1 ≤ w.1.val → w.1.val ≤ m₁ * (2 * d + 1) + q - d - 1 →
        n₁ * (2 * d + 1) - d - 2 ≤ w.2.val → w.2.val ≤ n₁ * (2 * d + 1) - 1 →
        ∀ i₁ j₁, i₁ < m₁ → j₁ < n₁ → (i₁, j₁) ≠ (m₁ - 1, n₁ - 1) →
        ((d + 1 : ℕ) : ℕ∞) ≤
          (cycleGraph m ⊠ cycleGraph n).edist (z (i₁, j₁)) w := by
      intro w hw1a hw1b hw2a hw2b i₁ j₁ hi₁ hj₁ hne
      by_cases hi_last : i₁ = m₁ - 1
      · have hj_lt : j₁ < n₁ - 1 := by by_contra hge; exact hne (Prod.ext hi_last (by omega))
        have h2 := hz2 i₁ j₁ hj₁; have hj_mul := mul_add_le_mul_of_lt (c := 2 * d + 1) hj_lt
        exact hpack_right (by omega) (by omega)
      · have h1 := hz1 i₁ j₁ hi₁
        have hi_mul := mul_add_le_mul_of_lt (c := 2 * d + 1) (show i₁ < m₁ - 1 by omega)
        exact hpack_left (by omega) (by omega)
    have hZzStar : ∀ i₁ j₁, i₁ < m₁ → j₁ < n₁ → (i₁, j₁) ≠ (m₁ - 1, n₁ - 1) →
        ((d + 1 : ℕ) : ℕ∞) ≤ (cycleGraph m ⊠ cycleGraph n).edist (z (i₁, j₁)) zStar :=
      hZCorner zStar (by dsimp [zStar]; omega) (by dsimp [zStar]; omega)
        (by dsimp [zStar]; omega) (by dsimp [zStar]; omega)
    have hZcStar : ∀ i₁ j₁, i₁ < m₁ → j₁ < n₁ → (i₁, j₁) ≠ (m₁ - 1, n₁ - 1) →
        ((d + 1 : ℕ) : ℕ∞) ≤
          (cycleGraph m ⊠ cycleGraph n).edist (z (i₁, j₁)) cStar :=
      hZCorner cStar (by dsimp [cStar]; omega) (by dsimp [cStar]; omega)
        (by dsimp [cStar]; omega) (by dsimp [cStar]; omega)
    have hAB : ∀ i, i < m₁ → ∀ j, j < n₁ - 1 →
        ((d + 1 : ℕ) : ℕ∞) ≤ (cycleGraph m ⊠ cycleGraph n).edist (a i) (b j) := by
      intro i hi j hj; rw [SimpleGraph.edist_comm]; have h2 := hb2 j hj
      have hm1 : 1 * (2 * d + 1) ≤ (j + 1) * (2 * d + 1) := Nat.mul_le_mul_right _ (by omega)
      have hm2 : (j + 1) * (2 * d + 1) ≤ (n₁ - 1) * (2 * d + 1) := Nat.mul_le_mul_right _ hj
      exact hpack_right (by dsimp [a]; omega) (by dsimp [a]; omega)
    have hAzStar : ∀ i, i < m₁ →
        ((d + 1 : ℕ) : ℕ∞) ≤ (cycleGraph m ⊠ cycleGraph n).edist (a i) zStar := by
      intro i hi; rw [SimpleGraph.edist_comm]
      exact hpack_right (by dsimp [a, zStar]; omega) (by dsimp [a, zStar]; omega)
    have hAcStar : ∀ i, i < m₁ →
        ((d + 1 : ℕ) : ℕ∞) ≤
          (cycleGraph m ⊠ cycleGraph n).edist (a i) cStar := by
      intro i hi; have h1 := ha1 i hi
      have hm1 : i * (2 * d + 1) ≤ (m₁ - 1) * (2 * d + 1) := Nat.mul_le_mul_right _ (by omega)
      exact hpack_left (by dsimp [cStar]; omega) (by dsimp [cStar]; omega)
    have hBzStar : ∀ j, j < n₁ - 1 →
        ((d + 1 : ℕ) : ℕ∞) ≤ (cycleGraph m ⊠ cycleGraph n).edist (b j) zStar := by
      intro j hj; rw [SimpleGraph.edist_comm]
      exact hpack_left (by dsimp [b, zStar]; omega) (by dsimp [b, zStar]; omega)
    have hBcStar : ∀ j, j < n₁ - 1 →
        ((d + 1 : ℕ) : ℕ∞) ≤ (cycleGraph m ⊠ cycleGraph n).edist (b j) cStar := by
      intro j hj; have h2 := hb2 j hj
      have hm1 : 1 * (2 * d + 1) ≤ (j + 1) * (2 * d + 1) := Nat.mul_le_mul_right _ (by omega)
      have hm2 : (j + 1) * (2 * d + 1) ≤ (n₁ - 1) * (2 * d + 1) := Nat.mul_le_mul_right _ hj
      exact hpack_right (by dsimp [cStar]; omega) (by dsimp [cStar]; omega)
    have hzStar_cStar : ((d + 1 : ℕ) : ℕ∞) ≤ (cycleGraph m ⊠ cycleGraph n).edist zStar cStar :=
      hpack_right (by dsimp [zStar, cStar]; omega) (by dsimp [zStar, cStar]; omega)
    intro u hu v hv huv
    rcases hmem_elim u (Finset.mem_coe.mp hu) with
      ⟨i₁, j₁, hi₁, hj₁, hne₁, rfl⟩ | ⟨i₁, hi₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩ | rfl | rfl <;>
      rcases hmem_elim v (Finset.mem_coe.mp hv) with
        ⟨i₂, j₂, hi₂, hj₂, hne₂, rfl⟩ | ⟨i₂, hi₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ | rfl | rfl
    · exact hZZ i₁ j₁ hi₁ hj₁ i₂ j₂ hi₂ hj₂ huv
    · exact hZA i₁ j₁ hi₁ hj₁ i₂ hi₂
    · exact hZB i₁ j₁ hi₁ hj₁ j₂ hj₂
    · exact hZzStar i₁ j₁ hi₁ hj₁ hne₁
    · exact hZcStar i₁ j₁ hi₁ hj₁ hne₁
    · rw [SimpleGraph.edist_comm]; exact hZA i₂ j₂ hi₂ hj₂ i₁ hi₁
    · exact hAA i₁ hi₁ i₂ hi₂ huv
    · exact hAB i₁ hi₁ j₂ hj₂
    · exact hAzStar i₁ hi₁
    · exact hAcStar i₁ hi₁
    · rw [SimpleGraph.edist_comm]; exact hZB i₂ j₂ hi₂ hj₂ j₁ hj₁
    · rw [SimpleGraph.edist_comm]; exact hAB i₂ hi₂ j₁ hj₁
    · exact hBB j₁ hj₁ j₂ hj₂ huv
    · exact hBzStar j₁ hj₁
    · exact hBcStar j₁ hj₁
    · rw [SimpleGraph.edist_comm]; exact hZzStar i₂ j₂ hi₂ hj₂ hne₂
    · rw [SimpleGraph.edist_comm]; exact hAzStar i₂ hi₂
    · rw [SimpleGraph.edist_comm]; exact hBzStar j₂ hj₂
    · exact absurd rfl huv
    · exact hzStar_cStar
    · rw [SimpleGraph.edist_comm]; exact hZcStar i₂ j₂ hi₂ hj₂ hne₂
    · rw [SimpleGraph.edist_comm]; exact hAcStar i₂ hi₂
    · rw [SimpleGraph.edist_comm]; exact hBcStar j₂ hj₂
    · rw [SimpleGraph.edist_comm]; exact hzStar_cStar
    · exact absurd rfl huv
  have hle : (cycleGraph m ⊠ cycleGraph n).packingDomNum d d ≤ S.card :=
    packingDomNum_le_card S ⟨hdom, hpack⟩
  have hCm := packingDomNum_cycleGraph_mod_eq hd le_rfl hm hm_mod
  have hCn := packingDomNum_cycleGraph_mod_eq hd le_rfl (by omega : 2 * d + 2 ≤ n) hn_mod
  have hprod : (((m₁ + 1) * (n₁ + 1) - 1 : ℕ) : ℕ∞) =
      ((m₁ + 1 : ℕ) : ℕ∞) * ((n₁ + 1 : ℕ) : ℕ∞) - 1 := by
    rw [← Nat.cast_mul, ENat.natCast_sub, Nat.cast_one]
  rw [hCm, hCn, ← hprod]
  exact hle.trans (Nat.cast_le.mpr hScard)

/-- Strict submultiplicativity for strong toruses: if $d \ge 1$, $p \le d$, $m \ge 2d + 2$, and
$n \ge 4d + 3$ are natural numbers such that $m \bmod (2d + 1), n \bmod (2d + 1) \in [1, d]$,
then $\gamma_d^p(C_m \boxtimes C_n) \le \gamma_d^p(C_m) \gamma_d^p(C_n) - 1$. -/
theorem theorem_5_3 (m n d p : ℕ) (hd : 1 ≤ d) (hpd : p ≤ d)
    (hm : 2 * d + 2 ≤ m) (hn : 4 * d + 3 ≤ n)
    (hm_mod : 1 ≤ m % (2 * d + 1) ∧ m % (2 * d + 1) ≤ d)
    (hn_mod : 1 ≤ n % (2 * d + 1) ∧ n % (2 * d + 1) ≤ d) :
    (cycleGraph m ⊠ cycleGraph n).packingDomNum d p ≤
      (cycleGraph m).packingDomNum d p * (cycleGraph n).packingDomNum d p - 1 := by
  rw [packingDomNum_cycleGraph_mod_eq hd hpd hm hm_mod,
    packingDomNum_cycleGraph_mod_eq hd hpd (by omega : 2 * d + 2 ≤ n) hn_mod,
    ← packingDomNum_cycleGraph_mod_eq hd le_rfl hm hm_mod,
    ← packingDomNum_cycleGraph_mod_eq hd le_rfl (by omega : 2 * d + 2 ≤ n) hn_mod]
  exact (proposition_2_1 (cycleGraph m ⊠ cycleGraph n) le_rfl hpd).trans
    (theorem_5_3_diag m n d hd hm hn hm_mod hn_mod)

end Theorem53

end Papers.arxiv_2510_02749

end
