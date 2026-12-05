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
public import Papers.arxiv_2510_02749.TorusLowerBound

/-!
# Strong Toruses with $\gamma_d^p(C_m \boxtimes C_n) \le \gamma_d^p(C_m)\gamma_d^p(C_n) - 2$

Formalization of Theorem 5.1 and Remark 5.2 of Bujtás, Iršič
Chenoweth, Klavžar, and Zhang, *"On $d$-distance $p$-packing domination number in strong
products"* (`arXiv:2510.02749`).

## Main declarations

- `Papers.arxiv_2510_02749.theorem_5_1`: for $t = 0$ or $t \ge 2$,
  $d = \lfloor 5(t + 1) / 2 \rfloor$, and $p = 3t + 2$, $\gamma_d^p(C_{11(t+1)}) = 3$ and
  $\gamma_d^p(C_{11(t+1)} \boxtimes C_{11(t+1)}) \le 7 =
  \gamma_d^p(C_{11(t+1)}) \gamma_d^p(C_{11(t+1)}) - 2$.
- `Papers.arxiv_2510_02749.remark_5_2_t_eq_one`: at $t = 1$ ($d = 5, p = 5$),
  $\gamma_5^5(C_{22}) = 2$.
- `Papers.arxiv_2510_02749.remark_5_2_exact_c11`: exact evaluation
  $\gamma_2^2(C_{11} \boxtimes C_{11}) = 7$.
- `Papers.arxiv_2510_02749.remark_5_2_infinite_family`: for $N = 55k + 11$ ($k \ge 0$),
  $\gamma_2^2(C_N) \gamma_2^2(C_{11}) = 33k + 9$ while
  $\gamma_2^2(C_N \boxtimes C_{11}) \le 33k + 7$.

## Source correspondence

- `\label{thm:C11(t+1)}` (Theorem 5.1): `theorem_5_1`.
- Remark 5.2 and following infinite family ($N = 55k + 11$): `remark_5_2_t_eq_one`,
  `remark_5_2_exact_c11`, `remark_5_2_infinite_family`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_02749

open SimpleGraph
open PaperLib.SimpleGraph (edist_strongProd)

/-! ### Cycle Metric and Arithmetic Helpers -/

section CycleHelpers

private def cycleFin (N : ℕ) [NeZero N] (a : ℕ) : Fin N :=
  ⟨a % N, Nat.mod_lt a (NeZero.pos N)⟩

private lemma cycleFin_val_of_lt (N : ℕ) [NeZero N] {a : ℕ} (ha : a < N) :
    (cycleFin N a).val = a :=
  Nat.mod_eq_of_lt ha

private lemma cycleFin_add (N : ℕ) [NeZero N] (a b : ℕ) :
    cycleFin N (a + b) = cycleFin N a + cycleFin N b := by
  ext; simp [cycleFin, Fin.val_add]

private lemma cycleFin_eq_of_lt (N : ℕ) [NeZero N] {a : ℕ} (ha : a < N) :
    cycleFin N a = ⟨a, ha⟩ := by
  ext; exact Nat.mod_eq_of_lt ha

private lemma cycleFin_mul_add (N : ℕ) [NeZero N] (q a : ℕ) :
    cycleFin N (N * q + a) = cycleFin N a := by
  ext; simp [cycleFin]

private lemma div_eq_of_mul_le_of_lt {a b q : ℕ} (hb : 0 < b)
    (hlo : q * b ≤ a) (hhi : a < (q + 1) * b) : a / b = q := by
  rw [Nat.mul_comm] at hhi
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hhi))
    ((Nat.le_div_iff_mul_le hb).mpr hlo)

private lemma mul_min_left_nat (k a b : ℕ) : k * min a b = min (k * a) (k * b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_left k h)]
  · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_left k h)]

private lemma mul_max_left_nat (k a b : ℕ) : k * max a b = max (k * a) (k * b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_left k h)]
  · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_left k h)]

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

end CycleHelpers

/-! ### Theorem 5.1 (`thm:C11(t+1)`) and Remark 5.2 -/

section Theorem51AndRemark52

private def baseC11Set : Finset (Fin 11 × Fin 11) :=
  {(2, 0), (3, 3), (4, 6), (7, 9), (8, 1), (9, 4), (10, 7)}

private lemma baseC11Set_card : baseC11Set.card = 7 := by decide

private lemma baseC11Set_pack :
    ∀ u ∈ baseC11Set, ∀ v ∈ baseC11Set, u ≠ v →
      3 ≤ max (cycleDist 11 u.1 v.1) (cycleDist 11 u.2 v.2) := by
  decide +kernel

private lemma baseC11Set_dom :
    ∀ x y : Fin 11, ∃ u ∈ baseC11Set, cycleDist 11 x u.1 ≤ 2 ∧ cycleDist 11 y u.2 ≤ 2 := by
  decide

private def scaleFin11 {k : ℕ} (hk : 1 ≤ k) (x : Fin 11) : Fin (11 * k) :=
  ⟨k * x.val, by have hx := x.isLt; nlinarith⟩

private lemma cycleDist_scaleFin11 {k : ℕ} (hk : 1 ≤ k) (x y : Fin 11) :
    cycleDist (11 * k) (scaleFin11 hk x) (scaleFin11 hk y) = k * cycleDist 11 x y := by
  have hsub_le : ∀ a b : Fin 11, a ≤ b →
      (scaleFin11 hk b - scaleFin11 hk a).val = k * (b - a).val := by
    intro a b hab
    have hab' : scaleFin11 hk a ≤ scaleFin11 hk b :=
      Fin.mk_le_mk.mpr (Nat.mul_le_mul_left k (Fin.mk_le_mk.mp hab))
    rw [Fin.coe_sub_iff_le.mpr hab', Fin.coe_sub_iff_le.mpr hab]
    dsimp [scaleFin11]; exact (Nat.mul_sub_left_distrib k b.val a.val).symm
  have hsub_lt : ∀ a b : Fin 11, a < b →
      (scaleFin11 hk a - scaleFin11 hk b).val = k * (a - b).val := by
    intro a b hab
    have hab' : scaleFin11 hk a < scaleFin11 hk b :=
      Fin.mk_lt_mk.mpr (Nat.mul_lt_mul_of_pos_left (Fin.mk_lt_mk.mp hab) hk)
    rw [Fin.coe_sub_iff_lt.mpr hab', Fin.coe_sub_iff_lt.mpr hab]
    dsimp [scaleFin11]
    rw [Nat.mul_sub_left_distrib, Nat.mul_add, Nat.mul_comm k 11]
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [cycleDist_def, cycleDist_def, hsub_le x y hlt.le, hsub_lt x y hlt, mul_min_left_nat]
  · simp
  · rw [cycleDist_def, cycleDist_def, hsub_lt y x hgt, hsub_le y x hgt.le, mul_min_left_nat]

private lemma exists_cycleDist_scaleFin11_le {k : ℕ} (hk : 1 ≤ k) (w : Fin (11 * k)) :
    ∃ x : Fin 11, cycleDist (11 * k) w (scaleFin11 hk x) ≤ k / 2 := by
  set q := w.val / k; set r := w.val % k
  have hdiv : q * k + r = w.val := by
    have h := Nat.div_add_mod w.val k; rw [Nat.mul_comm] at h; exact h
  have hk2 : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
  have hkmod : k % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt k (by decide))
  have hr_lt : r < k := Nat.mod_lt w.val hk
  have hq_lt : q < 11 := Nat.div_lt_of_lt_mul (by linarith [w.isLt])
  have hw_lt : w.val < 11 * k := w.isLt
  by_cases hr : r ≤ k / 2
  · refine ⟨⟨q, hq_lt⟩, cycleDist_le_of_abs_le ?_ ?_⟩ <;> (dsimp [scaleFin11]; nlinarith)
  · by_cases hq10 : q + 1 < 11
    · refine ⟨⟨q + 1, hq10⟩, cycleDist_le_of_abs_le ?_ ?_⟩ <;> (dsimp [scaleFin11]; nlinarith)
    · refine ⟨⟨0, by decide⟩, ?_⟩
      have hq_eq : q = 10 := by omega
      have hw_gt : (scaleFin11 hk ⟨0, by decide⟩).val < w.val := by
        dsimp [scaleFin11]; nlinarith
      refine cycleDist_le_of_wrap_le (Fin.mk_lt_mk.mpr hw_gt) ?_
      dsimp [scaleFin11]; nlinarith

/-- Strong-torus submultiplicativity gap of at least $2$: for $t = 0$ or $t \ge 2$, setting
$d = \lfloor \frac{5}{2}(t + 1) \rfloor$ and $p = 3t + 2$, we have
$\gamma_d^p(C_{11(t+1)}) = 3$ and
$\gamma_d^p(C_{11(t+1)} \boxtimes C_{11(t+1)}) \le 7 =
\gamma_d^p(C_{11(t+1)}) \gamma_d^p(C_{11(t+1)}) - 2$. -/
theorem theorem_5_1 (t : ℕ) (ht : t = 0 ∨ 2 ≤ t) :
    let d := (5 * (t + 1)) / 2
    let p := 3 * t + 2
    (cycleGraph (11 * (t + 1))).packingDomNum d p = 3 ∧
      (cycleGraph (11 * (t + 1)) ⊠ cycleGraph (11 * (t + 1))).packingDomNum d p ≤ 7 ∧
      (7 : ℕ∞) = (cycleGraph (11 * (t + 1))).packingDomNum d p *
        (cycleGraph (11 * (t + 1))).packingDomNum d p - 2 := by
  intro d p
  have hd_div : 2 * d + (5 * (t + 1)) % 2 = 5 * (t + 1) := Nat.div_add_mod (5 * (t + 1)) 2
  have hd_mod : (5 * (t + 1)) % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  have hm3 : 3 ≤ 11 * (t + 1) := by omega
  have hpd : p ≤ 2 * d := by omega
  have hm2 : 2 * d + 2 ≤ 11 * (t + 1) := by omega
  have hq3 : (11 * (t + 1) + 2 * d) / (2 * d + 1) = 3 :=
    div_eq_of_mul_le_of_lt (by omega) (by omega) (by omega)
  have hcycle : (cycleGraph (11 * (t + 1))).packingDomNum d p = 3 := by
    rw [packingDomNum_cycleGraph (11 * (t + 1)) d p hm3 hpd hm2, hq3]
    split_ifs with hcond
    · rfl
    · omega
  refine ⟨hcycle, ?_, ?_⟩
  · set k := t + 1
    have hk : 1 ≤ k := by omega
    let Xt : Finset (Fin (11 * k) × Fin (11 * k)) :=
      baseC11Set.image fun u ↦ (scaleFin11 hk u.1, scaleFin11 hk u.2)
    have hcard : Xt.card ≤ 7 := Finset.card_image_le.trans_eq baseC11Set_card
    have hpack : (cycleGraph (11 * k) ⊠ cycleGraph (11 * k)).IsPacking p
        (Xt : Set (Fin (11 * k) × Fin (11 * k))) := by
      rw [isPacking_iff]; intro a ha b hb hab
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      have huv : u ≠ v := fun heq ↦ hab (by rw [heq])
      have hmax := baseC11Set_pack u hu v hv huv
      rw [edist_strongProd, edist_cycleGraph, edist_cycleGraph, ← Nat.mono_cast.map_max,
        Nat.cast_le, cycleDist_scaleFin11 hk u.1 v.1, cycleDist_scaleFin11 hk u.2 v.2,
        ← mul_max_left_nat]
      have h3k : 3 * k ≤ k * max (cycleDist 11 u.1 v.1) (cycleDist 11 u.2 v.2) := by
        rw [Nat.mul_comm 3 k]; exact Nat.mul_le_mul_left k hmax
      omega
    have hdom : (cycleGraph (11 * k) ⊠ cycleGraph (11 * k)).IsDistDominatingSet d
        (Xt : Set (Fin (11 * k) × Fin (11 * k))) := by
      rintro ⟨w₁, w₂⟩
      obtain ⟨x₁, hx₁⟩ := exists_cycleDist_scaleFin11_le hk w₁
      obtain ⟨x₂, hx₂⟩ := exists_cycleDist_scaleFin11_le hk w₂
      obtain ⟨u, hu, hu₁, hu₂⟩ := baseC11Set_dom x₁ x₂
      refine ⟨(scaleFin11 hk u.1, scaleFin11 hk u.2),
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu), ?_⟩
      rw [edist_strongProd, max_le_iff]
      have htri : ∀ (w : Fin (11 * k)) (x z : Fin 11),
          cycleDist (11 * k) w (scaleFin11 hk x) ≤ k / 2 → cycleDist 11 x z ≤ 2 →
          (cycleGraph (11 * k)).edist w (scaleFin11 hk z) ≤ d := by
        intro w x z hwx hxz
        calc (cycleGraph (11 * k)).edist w (scaleFin11 hk z)
            ≤ (cycleGraph (11 * k)).edist w (scaleFin11 hk x) +
              (cycleGraph (11 * k)).edist (scaleFin11 hk x) (scaleFin11 hk z) :=
              (cycleGraph (11 * k)).edist_triangle
          _ = ((cycleDist (11 * k) w (scaleFin11 hk x) +
                k * cycleDist 11 x z : ℕ) : ℕ∞) := by
              rw [edist_cycleGraph, edist_cycleGraph, cycleDist_scaleFin11 hk, Nat.cast_add]
          _ ≤ d := by
              rw [Nat.cast_le]
              have hmul : k * cycleDist 11 x z ≤ k * 2 := Nat.mul_le_mul_left k hxz
              omega
      exact ⟨htri w₁ x₁ u.1 hx₁ hu₁, htri w₂ x₂ u.2 hx₂ hu₂⟩
    exact (packingDomNum_le_card Xt ⟨hdom, hpack⟩).trans (Nat.cast_le.mpr hcard)
  · rw [hcycle]; decide

/-- Excluded $t = 1$ boundary behavior ($d = 5$, $p = 5$): $\gamma_5^5(C_{22}) = 2$. -/
theorem remark_5_2_t_eq_one :
    let d := (5 * (1 + 1)) / 2
    let p := 3 * 1 + 2
    (cycleGraph 22).packingDomNum d p = 2 := by
  intro d p
  have hd : d = 5 := rfl; have hp : p = 5 := rfl
  rw [hd, hp, packingDomNum_cycleGraph 22 5 5 (by decide) (by decide) (by decide)]
  norm_num

/-- Exact value $\gamma_2^2(C_{11} \boxtimes C_{11}) = 7$. -/
theorem remark_5_2_exact_c11 :
    (cycleGraph 11 ⊠ cycleGraph 11).packingDomNum 2 2 = 7 := by
  have hup : (cycleGraph 11 ⊠ cycleGraph 11).packingDomNum 2 2 ≤ 7 := by
    simpa using (theorem_5_1 0 (Or.inl rfl)).2.1
  have hlo : (7 : ℕ∞) ≤ (cycleGraph 11 ⊠ cycleGraph 11).packingDomNum 2 2 := by
    have h1 := theorem_5_4_i 11 11 2 2
    by_cases htop : (cycleGraph 11 ⊠ cycleGraph 11).packingDomNum 2 2 = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hc] at h1 ⊢
      have hnat : ((11 + 2 * 2) / (2 * 2 + 1)) * 11 ≤ c * (2 * 2 + 1) := by exact_mod_cast h1
      have hdiv : (11 + 2 * 2) / (2 * 2 + 1) = 3 := by decide
      rw [hdiv] at hnat
      exact_mod_cast (by omega : 7 ≤ c)
  exact le_antisymm hup hlo

private def family52InteriorPts : Finset (Fin 8 × Fin 11) :=
  {(0, 0), (1, 3), (2, 6), (5, 9), (6, 1), (7, 4)}

private lemma family52Interior_dom :
    ∀ (s : Fin 5) (y : Fin 11), ∃ ab ∈ family52InteriorPts,
      Int.natAbs ((s.val : ℤ) - (ab.1.val : ℤ)) ≤ 2 ∧ cycleDist 11 y ab.2 ≤ 2 := by
  decide

private def family52SeamAnchors : Finset (Fin 11 × Fin 11) :=
  {(7, 9), (8, 1), (9, 4), (10, 7), (2, 0), (3, 3), (4, 6)}

private lemma family52Seam_dom :
    ∀ (s : Fin 6) (y : Fin 11), ∃ ab ∈ family52SeamAnchors,
      Int.natAbs ((s.val : ℤ) - (((ab.1.val + 4) % 11 : ℕ) : ℤ)) ≤ 2 ∧
        cycleDist 11 y ab.2 ≤ 2 := by
  decide

private lemma family52LastSeam_pack :
    3 ≤ cycleDist 11 (cycleFin 11 12) 7 ∧ 3 ≤ cycleDist 11 (cycleFin 11 15) 7 := by
  decide

private lemma cycleDist_fin11_sub (x y z : Fin 11) :
    cycleDist 11 (x - z) (y - z) = cycleDist 11 x y := by
  rw [cycleDist_def, cycleDist_def, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]

private lemma cycleFin11_last_triple (k c : ℕ) :
    cycleFin 11 (9 * (11 * k + 1) + c) = cycleFin 11 (9 + c) := by
  rw [show 9 * (11 * k + 1) + c = 11 * (9 * k) + (9 + c) by ring]
  exact cycleFin_mul_add 11 (9 * k) (9 + c)

private lemma cycleDist_cycleFin_shift_le (N : ℕ) [NeZero N] (base i j d : ℕ) (hi : i ≤ N)
    (hj : j ≤ N) (hij : Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d) :
    cycleDist N (cycleFin N (base + i)) (cycleFin N (base + j)) ≤ d := by
  have hcomm : ∀ z x y : Fin N, cycleDist N (z + x) (z + y) = cycleDist N x y := fun z x y ↦ by
    rw [cycleDist_def, cycleDist_def, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
  rw [cycleFin_add N, cycleFin_add N, hcomm]
  have hfN : cycleFin N N = ⟨0, NeZero.pos N⟩ := by ext; simp [cycleFin]
  rcases eq_or_ne i N with hiN | hi'
  · rcases eq_or_ne j N with hjN | hj'
    · rw [hiN, hjN, cycleDist_self]; exact Nat.zero_le d
    · have hj_lt : j < N := lt_of_le_of_ne hj hj'
      rw [hiN, hfN, cycleFin_eq_of_lt N hj_lt]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [cycleDist_self]; exact Nat.zero_le d
      · exact (cycleDist_comm _ _).trans_le
          (cycleDist_le_of_wrap_le hj0 (by dsimp only; omega))
  · have hi_lt : i < N := lt_of_le_of_ne hi hi'
    rcases eq_or_ne j N with hjN | hj'
    · rw [hjN, hfN, cycleFin_eq_of_lt N hi_lt]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [cycleDist_self]; exact Nat.zero_le d
      · exact cycleDist_le_of_wrap_le hi0 (by dsimp only; omega)
    · have hj_lt : j < N := lt_of_le_of_ne hj hj'
      rw [cycleFin_eq_of_lt N hi_lt, cycleFin_eq_of_lt N hj_lt]
      exact cycleDist_le_of_abs_le (by dsimp only; omega) (by dsimp only; omega)

/-- Infinite family of strong toruses with strict gap at least $2$: for every $k \ge 0$ and
$N = 55k + 11$, $\gamma_2^2(C_N) \gamma_2^2(C_{11}) = 33k + 9$ while
$\gamma_2^2(C_N \boxtimes C_{11}) \le 33k + 7$. -/
theorem remark_5_2_infinite_family (k : ℕ) :
    let N := 55 * k + 11
    (cycleGraph N).packingDomNum 2 2 * (cycleGraph 11).packingDomNum 2 2 =
        ((33 * k + 9 : ℕ) : ℕ∞) ∧
      (cycleGraph N ⊠ cycleGraph 11).packingDomNum 2 2 ≤ ((33 * k + 7 : ℕ) : ℕ∞) := by
  intro N
  have : NeZero N := ⟨by omega⟩
  have hN3 : 3 ≤ N := by omega
  have hN6 : 6 ≤ N := by omega
  have hNdiv : (N + 4) / 5 = 11 * k + 3 :=
    div_eq_of_mul_le_of_lt (by decide) (by omega) (by omega)
  have hCN : (cycleGraph N).packingDomNum 2 2 = ((11 * k + 3 : ℕ) : ℕ∞) := by
    rw [packingDomNum_cycleGraph N 2 2 hN3 (by decide) hN6, hNdiv]
    split_ifs with hcond
    · rfl
    · omega
  have hC11 : (cycleGraph 11).packingDomNum 2 2 = ((3 : ℕ) : ℕ∞) := by
    rw [packingDomNum_cycleGraph 11 2 2 (by decide) (by decide) (by decide)]
    split_ifs with h
    · norm_num
    · exact absurd (by decide : ((11 + 2 * 2) / (2 * 2 + 1)) * (2 + 1) ≤ 11) h
  refine ⟨?_, ?_⟩
  · rw [hCN, hC11, ← Nat.cast_mul]; congr 1; omega
  · let triple : ℕ → Finset (Fin N × Fin 11) := fun i ↦
      {(cycleFin N (5 * i + 2), cycleFin 11 (9 * i)),
       (cycleFin N (5 * i + 3), cycleFin 11 (9 * i + 3)),
       (cycleFin N (5 * i + 4), cycleFin 11 (9 * i + 6))}
    let seamPt : Fin N × Fin 11 := (⟨N - 1, by omega⟩, 7)
    let S : Finset (Fin N × Fin 11) :=
      ((Finset.range (11 * k + 2)).biUnion triple) ∪ {seamPt}
    have hScard : S.card ≤ 33 * k + 7 := by
      have hbi : ((Finset.range (11 * k + 2)).biUnion triple).card ≤ 3 * (11 * k + 2) := by
        calc ((Finset.range (11 * k + 2)).biUnion triple).card
            ≤ ∑ i ∈ Finset.range (11 * k + 2), (triple i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ Finset.range (11 * k + 2), 3 := Finset.sum_le_sum fun i _ ↦
              (Finset.card_insert_le _ _).trans
                (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
          _ = 3 * (11 * k + 2) := by simp [mul_comm]
      calc S.card
          ≤ ((Finset.range (11 * k + 2)).biUnion triple).card +
              ({seamPt} : Finset (Fin N × Fin 11)).card := Finset.card_union_le _ _
        _ ≤ 3 * (11 * k + 2) + 1 := Nat.add_le_add hbi (by simp)
        _ = 33 * k + 7 := by omega
    have htriple_mem : ∀ i, i < 11 * k + 2 →
        (cycleFin N (5 * i + 2), cycleFin 11 (9 * i)) ∈ S ∧
        (cycleFin N (5 * i + 3), cycleFin 11 (9 * i + 3)) ∈ S ∧
        (cycleFin N (5 * i + 4), cycleFin 11 (9 * i + 6)) ∈ S := by
      intro i hi
      have hmem : ∀ x ∈ triple i, x ∈ S := fun x hx ↦
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hx⟩)
      refine ⟨hmem _ (Finset.mem_insert_self _ _),
        hmem _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
        hmem _ (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
    have hseam_mem : seamPt ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self _)
    have hmem_cases : ∀ w ∈ S,
        w = seamPt ∨
        ∃ i, i < 11 * k + 2 ∧
          (w = (cycleFin N (5 * i + 2), cycleFin 11 (9 * i)) ∨
           w = (cycleFin N (5 * i + 3), cycleFin 11 (9 * i + 3)) ∨
           w = (cycleFin N (5 * i + 4), cycleFin 11 (9 * i + 6))) := by
      intro w hw
      rcases Finset.mem_union.mp hw with hbi | hsing
      · obtain ⟨i, hi, hwi⟩ := Finset.mem_biUnion.mp hbi
        simp only [triple, Finset.mem_insert, Finset.mem_singleton] at hwi
        exact Or.inr ⟨i, Finset.mem_range.mp hi, hwi⟩
      · exact Or.inl (Finset.mem_singleton.mp hsing)
    have hpack : (cycleGraph N ⊠ cycleGraph 11).IsPacking 2 (S : Set (Fin N × Fin 11)) := by
      rw [isPacking_iff]; intro u hu v hv huv
      have hseam_triple : ∀ w : Fin N × Fin 11, ∀ i, i < 11 * k + 2 →
          (w = (cycleFin N (5 * i + 2), cycleFin 11 (9 * i)) ∨
           w = (cycleFin N (5 * i + 3), cycleFin 11 (9 * i + 3)) ∨
           w = (cycleFin N (5 * i + 4), cycleFin 11 (9 * i + 6))) →
          ((3 : ℕ) : ℕ∞) ≤ (cycleGraph N ⊠ cycleGraph 11).edist w seamPt := by
        intro w i hi hw_eq
        by_cases hilast : i = 11 * k + 1
        · subst hilast
          rcases hw_eq with rfl | rfl | rfl
          · refine edist_strongProd_cycleGraph_pack_left (add_one_le_cycleDist_of_lt ?_ ?_) <;>
              (dsimp [seamPt]; rw [cycleFin_val_of_lt N (by omega)]; omega)
          · refine edist_strongProd_cycleGraph_pack_right ?_
            dsimp [seamPt]; rw [cycleFin11_last_triple k 3]; exact family52LastSeam_pack.1
          · refine edist_strongProd_cycleGraph_pack_right ?_
            dsimp [seamPt]; rw [cycleFin11_last_triple k 6]; exact family52LastSeam_pack.2
        · have hi_le : i ≤ 11 * k := by omega
          rcases hw_eq with rfl | rfl | rfl <;>
            (refine edist_strongProd_cycleGraph_pack_left (add_one_le_cycleDist_of_lt ?_ ?_) <;>
              (dsimp [seamPt]; rw [cycleFin_val_of_lt N (by omega)]; omega))
      rcases hmem_cases u (Finset.mem_coe.mp hu) with rfl | ⟨i₁, hi₁, hu_eq⟩ <;>
        rcases hmem_cases v (Finset.mem_coe.mp hv) with rfl | ⟨i₂, hi₂, hv_eq⟩
      · exact absurd rfl huv
      · rw [SimpleGraph.edist_comm]; exact hseam_triple v i₂ hi₂ hv_eq
      · exact hseam_triple u i₁ hi₁ hu_eq
      · by_cases hine : i₁ = i₂
        · subst hine
          refine edist_strongProd_cycleGraph_pack_right ?_
          rw [← cycleDist_fin11_sub u.2 v.2 (cycleFin 11 (9 * i₁))]
          rcases hu_eq with rfl | rfl | rfl <;> rcases hv_eq with rfl | rfl | rfl
          · exact absurd rfl huv
          · rw [cycleFin_add 11, add_sub_cancel_left, sub_self]; decide
          · rw [cycleFin_add 11, add_sub_cancel_left, sub_self]; decide
          · rw [cycleFin_add 11, add_sub_cancel_left, sub_self]; decide
          · exact absurd rfl huv
          · rw [cycleFin_add 11, cycleFin_add 11, add_sub_cancel_left, add_sub_cancel_left]
            decide
          · rw [cycleFin_add 11, add_sub_cancel_left, sub_self]; decide
          · rw [cycleFin_add 11, cycleFin_add 11, add_sub_cancel_left, add_sub_cancel_left]
            decide
          · exact absurd rfl huv
        · have hu1 : u.1.val = 5 * i₁ + 2 ∨ u.1.val = 5 * i₁ + 3 ∨ u.1.val = 5 * i₁ + 4 := by
            rcases hu_eq with rfl | rfl | rfl <;>
              (dsimp only; rw [cycleFin_val_of_lt N (by omega)]; omega)
          have hv1 : v.1.val = 5 * i₂ + 2 ∨ v.1.val = 5 * i₂ + 3 ∨ v.1.val = 5 * i₂ + 4 := by
            rcases hv_eq with rfl | rfl | rfl <;>
              (dsimp only; rw [cycleFin_val_of_lt N (by omega)]; omega)
          rcases lt_or_gt_of_ne hine with hlt | hgt
          · refine edist_strongProd_cycleGraph_pack_left (add_one_le_cycleDist_of_lt ?_ ?_) <;>
              (rcases hu1 with h | h | h <;> rcases hv1 with h' | h' | h' <;> omega)
          · rw [SimpleGraph.edist_comm]
            refine edist_strongProd_cycleGraph_pack_left (add_one_le_cycleDist_of_lt ?_ ?_) <;>
              (rcases hu1 with h | h | h <;> rcases hv1 with h' | h' | h' <;> omega)
    have hdom : (cycleGraph N ⊠ cycleGraph 11).IsDistDominatingSet 2
        (S : Set (Fin N × Fin 11)) := by
      rintro ⟨u, y⟩
      by_cases hint : 2 ≤ u.val ∧ u.val ≤ 55 * k + 6
      · set i := (u.val - 2) / 5; set s := (u.val - 2) % 5
        have hdiv : i * 5 + s = u.val - 2 := by
          have h := Nat.div_add_mod (u.val - 2) 5; rw [Nat.mul_comm] at h; exact h
        have hs_lt : s < 5 := Nat.mod_lt _ (by decide)
        have hi0 : i < 11 * k + 2 := by omega
        have hi1 : i + 1 < 11 * k + 2 := by omega
        obtain ⟨ab, hab_mem, hab_s, hab_y⟩ :=
          family52Interior_dom ⟨s, hs_lt⟩ (y - cycleFin 11 (9 * i))
        have hpts : ∃ v ∈ S,
            v.1.val = 5 * i + 2 + ab.1.val ∧ v.2 = cycleFin 11 (9 * i) + ab.2 := by
          have hm0 := htriple_mem i hi0; have hm1 := htriple_mem (i + 1) hi1
          have h9mul : 9 * (i + 1) = 9 * i + 9 := by ring
          simp only [family52InteriorPts, Finset.mem_insert, Finset.mem_singleton] at hab_mem
          rcases hab_mem with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨_, hm0.1, by dsimp only; exact cycleFin_val_of_lt N (by omega), by simp⟩
          · exact ⟨_, hm0.2.1, by dsimp only; exact cycleFin_val_of_lt N (by omega),
              by dsimp only; rw [cycleFin_add 11]; rfl⟩
          · exact ⟨_, hm0.2.2, by dsimp only; exact cycleFin_val_of_lt N (by omega),
              by dsimp only; rw [cycleFin_add 11]; rfl⟩
          · exact ⟨_, hm1.1, by dsimp only; rw [cycleFin_val_of_lt N (by omega)]; omega,
              by dsimp only; rw [h9mul, cycleFin_add 11]; rfl⟩
          · exact ⟨_, hm1.2.1, by dsimp only; rw [cycleFin_val_of_lt N (by omega)]; omega,
              by dsimp only; rw [show 9 * (i + 1) + 3 = 9 * i + 12 by ring, cycleFin_add 11]; rfl⟩
          · exact ⟨_, hm1.2.2, by dsimp only; rw [cycleFin_val_of_lt N (by omega)]; omega,
              by dsimp only; rw [show 9 * (i + 1) + 6 = 9 * i + 15 by ring, cycleFin_add 11]; rfl⟩
        obtain ⟨v, hvS, hv1, hv2⟩ := hpts
        refine ⟨v, Finset.mem_coe.mpr hvS, edist_strongProd_cycleGraph_dom ?_ ?_⟩
        · exact cycleDist_le_of_abs_le (by dsimp at hab_s ⊢; omega) (by dsimp at hab_s ⊢; omega)
        · rw [← cycleDist_fin11_sub y v.2 (cycleFin 11 (9 * i)), hv2, add_sub_cancel_left]
          exact hab_y
      · have hseam_u : ∃ s : Fin 6, u = cycleFin N (55 * k + 7 + s.val) := by
          rcases lt_or_ge u.val 2 with hu2 | hu2
          · rcases Nat.eq_zero_or_pos u.val with hu0 | hu1
            · refine ⟨⟨4, by decide⟩, ?_⟩
              rw [show 55 * k + 7 + (⟨4, by decide⟩ : Fin 6).val = N * 1 + 0 by dsimp; omega,
                cycleFin_mul_add N, cycleFin_eq_of_lt N (by omega)]
              exact Fin.ext hu0
            · have hu_eq : u.val = 1 := by omega
              refine ⟨⟨5, by decide⟩, ?_⟩
              rw [show 55 * k + 7 + (⟨5, by decide⟩ : Fin 6).val = N * 1 + 1 by dsimp; omega,
                cycleFin_mul_add N, cycleFin_eq_of_lt N (by omega)]
              exact Fin.ext hu_eq
          · refine ⟨⟨u.val - (55 * k + 7), by omega⟩, ?_⟩
            rw [show 55 * k + 7 + (⟨u.val - (55 * k + 7), by omega⟩ : Fin 6).val = u.val by
              dsimp; omega, cycleFin_eq_of_lt N u.isLt]
        obtain ⟨s, rfl⟩ := hseam_u
        obtain ⟨ab, hab_mem, hab_s, hab_y⟩ := family52Seam_dom s y
        have hm0 := htriple_mem 0 (by omega); have hmlast := htriple_mem (11 * k + 1) (by omega)
        have hanchor_mem : (cycleFin N (55 * k + 7 + (ab.1.val + 4) % 11), ab.2) ∈ S := by
          simp only [family52SeamAnchors, Finset.mem_insert, Finset.mem_singleton] at hab_mem
          rcases hab_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · have h1 : 55 * k + 7 + ((7 : Fin 11).val + 4) % 11 = 5 * (11 * k + 1) + 2 := by
              dsimp; omega
            have h2 : (9 : Fin 11) = cycleFin 11 (9 * (11 * k + 1)) := by
              rw [← add_zero (9 * (11 * k + 1)), cycleFin11_last_triple k 0]; rfl
            rw [h1, h2]; exact hmlast.1
          · have h1 : 55 * k + 7 + ((8 : Fin 11).val + 4) % 11 = 5 * (11 * k + 1) + 3 := by
              dsimp; omega
            have h2 : (1 : Fin 11) = cycleFin 11 (9 * (11 * k + 1) + 3) := by
              rw [cycleFin11_last_triple k 3]; decide
            rw [h1, h2]; exact hmlast.2.1
          · have h1 : 55 * k + 7 + ((9 : Fin 11).val + 4) % 11 = 5 * (11 * k + 1) + 4 := by
              dsimp; omega
            have h2 : (4 : Fin 11) = cycleFin 11 (9 * (11 * k + 1) + 6) := by
              rw [cycleFin11_last_triple k 6]; decide
            rw [h1, h2]; exact hmlast.2.2
          · rw [show 55 * k + 7 + ((10 : Fin 11).val + 4) % 11 = N - 1 by dsimp; omega,
              cycleFin_eq_of_lt N (by omega)]; exact hseam_mem
          · have h1 : 55 * k + 7 + ((2 : Fin 11).val + 4) % 11 = N * 1 + (5 * 0 + 2) := by
              dsimp; omega
            have h2 : (0 : Fin 11) = cycleFin 11 (9 * 0) := by decide
            rw [h1, cycleFin_mul_add N, h2]; exact hm0.1
          · have h1 : 55 * k + 7 + ((3 : Fin 11).val + 4) % 11 = N * 1 + (5 * 0 + 3) := by
              dsimp; omega
            have h2 : (3 : Fin 11) = cycleFin 11 (9 * 0 + 3) := by decide
            rw [h1, cycleFin_mul_add N, h2]; exact hm0.2.1
          · have h1 : 55 * k + 7 + ((4 : Fin 11).val + 4) % 11 = N * 1 + (5 * 0 + 4) := by
              dsimp; omega
            have h2 : (6 : Fin 11) = cycleFin 11 (9 * 0 + 6) := by decide
            rw [h1, cycleFin_mul_add N, h2]; exact hm0.2.2
        refine ⟨_, Finset.mem_coe.mpr hanchor_mem, edist_strongProd_cycleGraph_dom ?_ hab_y⟩
        have hmod11 : (ab.1.val + 4) % 11 ≤ N := by
          have := Nat.mod_lt (ab.1.val + 4) (by decide : 0 < 11); omega
        exact cycleDist_cycleFin_shift_le N (55 * k + 7) s.val ((ab.1.val + 4) % 11) 2
          (by omega) hmod11 hab_s
    exact (packingDomNum_le_card S ⟨hdom, hpack⟩).trans (Nat.cast_le.mpr hScard)

end Theorem51AndRemark52

end Papers.arxiv_2510_02749

end
