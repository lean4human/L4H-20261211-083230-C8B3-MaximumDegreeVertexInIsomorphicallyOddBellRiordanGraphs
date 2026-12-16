import Mathlib
import Target

private def bellEvenCoefficient (k : ℕ) : ℕ :=
  if k = 0 ∨ k = 2 ∨ k = 12 ∨ k = 14 then 1 else 0

private def bellReduce : ℕ → ℕ → ℕ
  | 0, k => bellEvenCoefficient k
  | n + 1, k =>
    if k % 2 = 1 then bellReduce n (k / 2) else bellEvenCoefficient k

private theorem bellReduce_step (n k : ℕ) (h : k ≤ n) :
    bellReduce (n + 1) k = bellReduce n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    simp only [bellReduce]
    split
    · exact ih (k / 2) (by omega)
    · rfl

private theorem bellReduce_eq (n k : ℕ) (h : k ≤ n) :
    bellReduce n k = bellReduce k k := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    by_cases hk : k ≤ n
    · rw [bellReduce_step n k hk, ih hk]
    · rw [show n + 1 = k by omega]

private def bellCoefficient (k : ℕ) : ℕ := bellReduce k k

private theorem bellCoefficient_odd (k : ℕ) :
    bellCoefficient (2 * k + 1) = bellCoefficient k := by
  unfold bellCoefficient
  rw [bellReduce, ite_eq_left (by omega : (2 * k + 1) % 2 = 1),
    show (2 * k + 1) / 2 = k by omega]
  exact bellReduce_eq (2 * k) k (by omega)

private def bellSeries : PowerSeries ℤ :=
  PowerSeries.mk (fun k => (bellCoefficient k : ℤ))

private def shiftedCoefficient (k : ℕ) : ZMod 2 :=
  match k with
  | 0 => 0
  | k + 1 => bellCoefficient k

-- Row j records the first 27 coefficients of g (Xg)^j over ZMod 2.
private def bellRows : Array ℕ :=
  Array.mk [41998511, 41978026, 80059532, 8423560, 49337840, 44073120, 8488128,
    8421504, 125284096, 35826176, 84970496, 34816, 86372352, 2138112,
    88391680, 32768, 11468800, 11141120, 76283904, 8912896, 99614720,
    10485760, 79691776, 8388608, 117440512, 33554432, 67108864]

private def bellRow (j k : ℕ) : ZMod 2 :=
  if (bellRows[j]?.getD 0).testBit k then 1 else 0

private def sumTerms {M : Type*} [AddMonoid M] (f : ℕ → M) : ℕ → M
  | 0 => 0
  | n + 1 => sumTerms f n + f n

private theorem sumTerms_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    sumTerms f n = (Finset.range n).sum f := by
  induction n with
  | zero => simp [sumTerms]
  | succ n ih => rw [sumTerms, Finset.sum_range_succ, ih]

private theorem bellRow_zero :
    ∀ k : Fin 27, bellRow 0 k = (bellCoefficient k : ZMod 2) := by
  decide

private theorem bellRow_succ :
    ∀ j : Fin 26, ∀ k : Fin 27,
      bellRow (j.val + 1) k =
        sumTerms (fun a => bellRow j a * shiftedCoefficient (k.val - a)) (k.val + 1) := by
  decide

private def bellSeriesMod : PowerSeries (ZMod 2) :=
  PowerSeries.map (Int.castRingHom (ZMod 2)) bellSeries

private theorem coeff_bellSeriesMod (k : ℕ) :
    PowerSeries.coeff k bellSeriesMod = (bellCoefficient k : ZMod 2) := by
  simp [bellSeriesMod, bellSeries, PowerSeries.coeff_map]

private theorem coeff_shifted (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * bellSeriesMod) = shiftedCoefficient k := by
  cases k with
  | zero => exact PowerSeries.coeff_zero_X_mul _
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_bellSeriesMod]
    rfl

private theorem bellRow_correct (j : ℕ) (hj : j < 27) (k : ℕ) (hk : k < 27) :
    PowerSeries.coeff k (bellSeriesMod * (PowerSeries.X * bellSeriesMod) ^ j) =
      bellRow j k := by
  induction j generalizing k with
  | zero =>
    simpa [coeff_bellSeriesMod] using (bellRow_zero ⟨k, hk⟩).symm
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b =>
          PowerSeries.coeff a (bellSeriesMod * (PowerSeries.X * bellSeriesMod) ^ j) *
            PowerSeries.coeff b (PowerSeries.X * bellSeriesMod)),
      bellRow_succ ⟨j, by omega⟩ ⟨k, hk⟩, sumTerms_eq]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [ih (by omega) a (by have := Finset.mem_range.mp ha; omega), coeff_shifted]

private theorem bellParity (j k : ℕ) (hj : j < 27) (hk : k < 27) :
    (PowerSeries.coeff k (bellSeries * (PowerSeries.X * bellSeries) ^ j) % 2).toNat =
      (bellRow j k).val := by
  let r := PowerSeries.coeff k (bellSeries * (PowerSeries.X * bellSeries) ^ j)
  change (r % 2).toNat = _
  have hf : (r : ZMod 2) = bellRow j k := by
    simpa only [bellSeriesMod, ← PowerSeries.map_X (Int.castRingHom (ZMod 2)),
      ← map_mul, ← map_pow, PowerSeries.coeff_map, Int.coe_castRingHom]
      using bellRow_correct j hj k hk
  rw [← hf]
  exact (congrArg Int.toNat (ZMod.val_intCast (n := 2) r)).symm

private def bellAdjacency (i j : ℕ) : ℕ :=
  if j < i then (bellRow j (i - 1)).val
  else if i < j then (bellRow i (j - 1)).val
  else 0

private theorem bellDegree (i : ℕ) (hi : i < 28) :
    ((Finset.range 28).sum fun j =>
      if j < i then
        (PowerSeries.coeff (i - 1) (bellSeries * (PowerSeries.X * bellSeries) ^ j) % 2).toNat
      else if i < j then
        (PowerSeries.coeff (j - 1) (bellSeries * (PowerSeries.X * bellSeries) ^ i) % 2).toNat
      else 0) =
    sumTerms (bellAdjacency i) 28 := by
  rw [sumTerms_eq]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  unfold bellAdjacency
  split_ifs
  · exact bellParity _ _ (by omega) (by omega)
  · exact bellParity _ _ (by omega) (by omega)
  · rfl

private theorem bellDegree_eight : sumTerms (bellAdjacency 8) 28 = 23 := by decide
private theorem bellDegree_sixteen : sumTerms (bellAdjacency 16) 28 = 22 := by decide

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h0 : PowerSeries.coeff 0 bellSeries % 2 = 1 := by
    simp only [bellSeries, PowerSeries.coeff_mk]
    decide
  have hOdd (k : ℕ) : PowerSeries.coeff (2 * k + 1) bellSeries % 2 =
      PowerSeries.coeff k bellSeries % 2 := by
    simp only [bellSeries, PowerSeries.coeff_mk, bellCoefficient_odd]
  have hdeg := h 28 4 bellSeries (by decide) (by decide) (by decide) h0 hOdd 8 (by decide)
  dsimp only at hdeg
  rw [bellDegree 8 (by decide), show 2 ^ 4 = (16 : ℕ) by decide,
    bellDegree 16 (by decide), bellDegree_eight, bellDegree_sixteen] at hdeg
  omega
