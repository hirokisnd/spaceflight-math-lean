# spaceflight-math-lean

宇宙航行に使われる数学を、[Lean 4](https://lean-lang.org) で機械検証した定理集です。
Machine-checked mathematics for spaceflight, in Lean 4 with Mathlib.

A machine-readable index of all theorems is in [`theorems.json`](theorems.json).

## 日本語

### 何を証明したか

**テーマ1: 姿勢制御**

人工衛星の代表的な姿勢制御（クォータニオン・フィードバック）について、次の2つを証明しました。

1. **必ず止まる** (`attitude_control_converges`): どんな姿勢から、どんな速さで回転していても、衛星は必ず目標姿勢に向き、回転が止まります。
2. **そのような運動は必ず存在する** (`exists_controlled_motion`): どの初期状態からも、制御された運動が未来のすべての時刻で定まります。1の定理が「対象のない空の主張」ではないことの保証です。

トルクは `u = -k ε - D ω` です。`ε` は姿勢誤差クォータニオンのベクトル部、`ω` は角速度、`k > 0`、`D` は正定値行列です。式に慣性行列 `J` が入らないので、**衛星の質量分布を正確に知らなくても結論が成り立ちます**。

**テーマ2: 磁気による回転の停止（Bドット系の制御）**

放出直後などに回転している衛星を、電磁石と地球の磁場だけで止める制御です。磁気モーメントは `m = k (ω × B)` です。

1. **必ず止まる** (`detumbling_converges`): 軌道上で磁場の向きが十分に動き続けるなら、どんな回転も必ず止まります。
2. **極軌道なら条件が成り立つ** (`detumbling_converges_polar_orbit`): 地球の磁場を双極子とみなし、両極の上を通る円軌道を回る場合は、条件が満たされ、回転は必ず止まります。
3. **そのような運動は必ず存在する** (`exists_detumbling_motion`)。

### 人が確かめる箇所

証明の正しさは Lean が判定します。人が読む必要があるのは、定義と定理の文だけです。テーマ2では [`SpaceflightMath/DetumblingStatement.lean`](SpaceflightMath/DetumblingStatement.lean) と、上に挙げた3つの定理の文です。テーマ1では次の2か所です。

- [`SpaceflightMath/Statement.lean`](SpaceflightMath/Statement.lean): 運動方程式と用語の定義（約50行、証明なし）
- [`SpaceflightMath/AttitudeControl.lean`](SpaceflightMath/AttitudeControl.lean) の `attitude_control_converges` と、[`SpaceflightMath/Existence.lean`](SpaceflightMath/Existence.lean) の `exists_controlled_motion` の、`:=` より前の部分

符号や係数の書き間違いは [`SpaceflightMath/Conventions.lean`](SpaceflightMath/Conventions.lean) の定理で検査しています。

### この定理が言っていないこと

理想化した剛体モデルについての定理です。トルクの上限、センサーの誤差や遅れ、離散時間の制御、外乱、柔軟構造、ホイールの角運動量、収束の速さ、動く目標の追尾は扱っていません。目標姿勢へ遠回りする場合があること（unwinding）も排除していません。実機の安全性を保証するものではありません。

テーマ2の `m = k (ω × B)` は、Bドット則 `m = -k dB/dt` から、軌道運動による磁場の変化の項を省いたものです。省かない場合は小さな回転が残りうるため、この定理の対象外です。また、理想的な双極子磁場では、極軌道以外の円軌道はこの条件を満たしません。その場合に止まるかどうかについて、この定理は何も言っていません。

## English

### What is proved

**Topic 1: attitude control.** For a rigid spacecraft with inertia matrix `J`, body angular velocity `ω` and attitude error quaternion `(η, ε)`, under the feedback torque `u = -k ε - D ω`:

1. `attitude_control_converges`: if `J` is symmetric positive definite, `k > 0` and `D` is positive definite, then **every** motion satisfies `ω(t) → 0` and `R(η(t), ε(t)) → I`, from any initial attitude and any initial angular velocity. The control law does not use `J`.
2. `exists_controlled_motion`: from every initial angular velocity and every initial unit quaternion, a motion exists for all `t ≥ 0`.

```lean
theorem attitude_control_converges
    (hJsymm : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 < k) (hD : PositiveDefinite D)
    (h : IsControlledMotion J D k ω η ε) :
    Tendsto ω atTop (𝓝 0) ∧
      Tendsto (fun t => rotationMatrix (η t) (ε t)) atTop (𝓝 1)
```

**Topic 2: magnetic detumbling.** With the magnetic dipole `m = k (ω × B)` and `k > 0`:

1. `detumbling_converges`: if the field sweeps (within every time window of some fixed length it crosses every plane through the origin; it is also bounded, bounded away from zero, and has a bounded derivative), then `ω(t) → 0` for **every** motion.
2. `detumbling_converges_polar_orbit`: this applies to a dipole field on every circular polar orbit.
3. `exists_detumbling_motion`: a motion exists for all `t ≥ 0` from every initial state.

```lean
theorem detumbling_converges_polar_orbit
    (hJsymm : J.IsSymm) (hJ : PositiveDefinite J) (hk : 0 < k) (hμ : μ ≠ 0) (hn : 0 < n)
    (h : IsDetumblingMotion J k (polarDipoleField μ n) ω R) :
    Tendsto ω atTop (𝓝 0)
```

### What a human has to check

Only the definitions in `SpaceflightMath/Statement.lean` and `SpaceflightMath/DetumblingStatement.lean`, and the statements of the main theorems. Sign conventions are cross-checked by the theorems in `SpaceflightMath/Conventions.lean`, in particular `R' = R [ω]ₓ`.

### What is not covered

Actuator saturation, sensor noise or delay, sampled control, disturbance torques, flexible modes, wheel momentum, convergence rates and moving targets. Unwinding (reaching the target by the long way round) is not excluded. This is a theorem about an idealised model, not a safety certificate for flight hardware.

For detumbling, `m = k (ω × B)` is the B-dot law `m = -k dB/dt` without the term from the change of the field along the orbit. The full B-dot law can leave a small residual rotation and is not covered. In an ideal dipole field, non-polar circular orbits do not satisfy the sweeping condition, and the theorem makes no claim about them.

### Method

The energy `k (|ε|² + (1-η)²) + ½ ω·Jω` decreases at rate `ω·Dω`. Two applications of a Barbalat-type lemma (`barbalat`) give `ω → 0` and then `ε → 0`. Existence uses Picard–Lindelöf on a cut-off vector field; the cutoff only changes the speed along trajectories, so the energy bound shows that it is never active.

For detumbling, the energy decreases at rate `k |ω × B|²`, so `ω × B → 0` and the torque vanishes. The angular momentum is then almost constant in inertial space over each window. When the field is orthogonal to it, `ω` is almost parallel to `B` and the energy `½ ω·Jω` must be small.

### Background

The mathematics is classical; the contribution here is the machine-checked proof.

- B. Wie and P. M. Barba, *Quaternion Feedback for Spacecraft Large Angle Maneuvers*, Journal of Guidance, Control, and Dynamics, 1985.
- J. T.-Y. Wen and K. Kreutz-Delgado, *The Attitude Control Problem*, IEEE Transactions on Automatic Control, 1991.
- G. Avanzini and F. Giulietti, *Magnetic Detumbling of a Rigid Spacecraft*, Journal of Guidance, Control, and Dynamics 35, 1326–1334, 2012. [doi:10.2514/1.53074](https://doi.org/10.2514/1.53074)

The proof of the detumbling theorem and its sweeping condition were worked out for this repository. They have not been compared in detail with the published proof.

## Build

```sh
lake exe cache get
lake build
lake env lean Audit.lean   # fails if anything beyond the three standard axioms is used
```

Lean and Mathlib versions: v4.37.1.

## Provenance

Statements and proofs were written by Claude (Anthropic) at the request of [@hirokisnd](https://github.com/hirokisnd) and checked by Lean. They have not been reviewed by a control engineer.

License: Apache-2.0.
