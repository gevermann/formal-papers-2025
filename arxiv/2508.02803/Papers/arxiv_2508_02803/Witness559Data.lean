module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Jaech, Alan Joseph, "Further
   Improvements to the Lower Bound for an Autoconvolution Inequality", arXiv:2508.02803 (v2),
   https://arxiv.org/abs/2508.02803v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02803.DiscreteObjective

/-!
# Explicit 559-Interval Step Function Witness Data

This module encodes the 559-interval step-function heights from Appendix A of Aaron Jaech and
Alan Joseph, *Further Improvements to the Lower Bound for an Autoconvolution Inequality*
(`arXiv:2508.02803v2`), together with fast lookup and regularity properties of the resulting
step function $f_{559}$ supported on $[-1/4, 1/4]$.

## Main declarations

- `Papers.«arxiv-2508.02803».heights559Table` and `Papers.«arxiv-2508.02803».heights559Numerator`:
  the 559 integer numerators $a_i \in \mathbb{N}$ such that the heights in Appendix A are
  $h_i = a_i / 10^8$.
- `Papers.«arxiv-2508.02803».heights559Rat` and `Papers.«arxiv-2508.02803».heights559`:
  the rational and real 559-interval height vectors.
- `Papers.«arxiv-2508.02803».witnessStepFunc559`: the 559-interval step function on $[-1/4, 1/4]$.

## Source correspondence

- Appendix A (`main.tex`, lines 242–340):
  559-interval step-function heights.
-/

public section

open MeasureTheory Set Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_02803

section Witness559Data

private def heights559Row0 : Array ℕ := #[
   22070312,  30468750,  72656250, 102343750, 125000000, 148437500,
  157031250, 167968750, 183593750, 190625000, 191406250, 194531250,
  201562500, 182031250, 173437500, 144531250, 114062500, 110156250,
   96484375,  89062500,  92187500,  84765625,  84375000,  88281250,
   92578125,  93359375,  80859375,  91796875,  83984375,  91796875,
   87500000,  69531250,  73437500,  64062500,  58984375,  56250000,
   56640625,  56250000,  73828125,  78515625,  79687500,  70312500,
   62500000,  62500000,  61718750,  62109375,  54687500,  49804688,
   49023438,  45898438,  42382812,         0,         0,         0,
          0,         0,         0,         0,         0,         0]

private def heights559Row1 : Array ℕ := #[
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0,         0,         0]

private def heights559Row2 : Array ℕ := #[
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0,         0,         0]

private def heights559Row3 : Array ℕ := #[
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0,  20898438,  17773438,
   29492188,  39843750,         0,  47265625,  43945312,  44531250,
   61328125,  67187500, 105468750,         0,  82812500,  80078125,
   74218750,  79687500,  82031250,  89843750,  82421875,  61718750,
   53125000,  62500000,  51953125,  34960938,  94921875,  33007812,
   39453125,  58203125,  36914062,  40429688,  46875000,  49023438,
   44335938,  46875000,  36523438,  33203125,  21582031,  50390625,
   24707031,  35937500,  40625000,  45117188,         0,  43359375]

private def heights559Row4 : Array ℕ := #[
   40625000,  34570312,  31445312,  42968750,  35156250,  34570312,
   40429688,  24902344,  33398438,  24511719,  42382812,  58593750,
   52343750,  46289062,  40234375,  49218750,  47656250,  56640625,
   52734375,  61328125,  58203125,  37109375,  25390625,  49023438,
   51171875,  61328125,  51953125,  24707031,  30664062,  60546875,
   59765625,  48828125,  47265625,  56250000,  49609375,  30859375,
   40820312,  47656250,  52734375,  42187500,  19433594,  20800781,
   50000000,  55468750,  47460938,  38476562,  39648438,  55078125,
   45507812,  21777344,  31835938,  53906250,  51953125,  25976562,
   25781250,  51171875,  52734375,  52734375,  37109375,  39453125]

private def heights559Row5 : Array ℕ := #[
   52734375,  42773438,  37890625,  33984375,  46484375,  52734375,
   40625000,  42773438,  67968750,  32617188,  48046875,  31054688,
   42968750,  38085938,  44140625,  44335938,  64453125,  66015625,
   35546875,  25390625,  30078125,  66796875,  56640625,  44531250,
   25585938,  36132812,  34960938,  39257812,  51953125,  85546875,
   58593750,   3662109,         0,         0,  75000000,  73828125,
   69921875,  27929688,  45117188,  35546875,  56250000,  66406250,
   73046875,  14550781,         0,         0,         0,  36328125,
   87500000,  94140625,  34179688,  65234375,  48632812,  67968750,
   76171875,  45507812,         0,         0,         0,         0]

private def heights559Row6 : Array ℕ := #[
          0,  75781250, 111718750,  73437500,  55468750,  95703125,
   85937500,  76562500,  16406250,         0,         0,         0,
          0,         0,  16503906, 132031250,  73828125,  92187500,
  136718750,  72265625,  32226562,         0,         0,         0,
          0,         0,         0,         0, 131250000,  96093750,
  135156250, 165625000,         0,         0,         0,         0,
          0,         0,         0,         0,         0, 109375000,
  151562500, 102343750,  48437500,         0,         0,         0,
          0,         0,         0,         0,         0,         0,
   52734375, 157031250, 112500000,  49609375,         0,         0]

private def heights559Row7 : Array ℕ := #[
          0,         0,         0,         0,         0,         0,
          0,  69921875, 196093750, 148437500,         0,         0,
          0,         0,         0,         0,         0,         0,
          0,         0,  43164062, 182812500, 124218750,         0,
          0,         0,         0,         0,         0,         0,
          0,         0,         0,  33984375, 199218750,  98437500,
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0,         0, 191406250,
   91406250,         0,         0,         0,         0,         0,
          0,         0,         0,         0,         0,         0]

private def heights559Row8 : Array ℕ := #[
  200000000,  84765625,         0,         0,         0,         0,
          0,         0,         0,         0,         0,         0,
          0, 171875000,  71875000,         0,         0,         0,
          0,         0,         0,         0,         0,         0,
          0,         0, 157812500,  30468750,         0,         0,
          0,         0,         0,         0,         0,         0,
          0,         0,         0, 152343750,         0,         0,
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0, 145312500,         0,
          0,         0,         0,         0,         0,         0]

private def heights559Row9 : Array ℕ := #[
          0,         0,         0,         0,         0, 120312500,
          0,         0,         0,         0,         0,         0,
          0,         0,         0,         0,         0,         0,
   65625000]

/-- 10-row chunked table storing the 559 integer numerators $a_i$ from Appendix A. -/
def heights559Table : Array (Array ℕ) :=
  #[heights559Row0, heights559Row1, heights559Row2, heights559Row3, heights559Row4,
    heights559Row5, heights559Row6, heights559Row7, heights559Row8, heights559Row9]

/-- Total number of stored entries across all rows of `heights559Table` (equals `559`). -/
theorem heights559Table_total_size :
    (heights559Table.foldl (fun acc r ↦ acc + r.size) 0) = 559 := by
  decide

/-- The $i$-th integer numerator $a_i$ from Appendix A, representing $h_i = a_i / 10^8$. -/
def heights559Numerator (i : ℕ) : ℕ :=
  (heights559Table[i / 60]!)[i % 60]!

/-- Decision-tree lookup of the 559 integer numerators $a_i$ for fast kernel evaluation. -/
abbrev heights559Fast (i : ℕ) : ℕ :=
  if i < 51 then
    if i < 25 then
      if i < 12 then
        if i < 6 then
          if i < 3 then
            if i < 1 then
              22070312
            else
              if i = 1 then 30468750 else 72656250
          else
            if i < 4 then
              102343750
            else
              if i = 4 then 125000000 else 148437500
        else
          if i < 9 then
            if i < 7 then
              157031250
            else
              if i = 7 then 167968750 else 183593750
          else
            if i < 10 then
              190625000
            else
              if i = 10 then 191406250 else 194531250
      else
        if i < 18 then
          if i < 15 then
            if i < 13 then
              201562500
            else
              if i = 13 then 182031250 else 173437500
          else
            if i < 16 then
              144531250
            else
              if i = 16 then 114062500 else 110156250
        else
          if i < 21 then
            if i < 19 then
              96484375
            else
              if i = 19 then 89062500 else 92187500
          else
            if i < 23 then
              if i = 21 then 84765625 else 84375000
            else
              if i = 23 then 88281250 else 92578125
    else
      if i < 38 then
        if i < 31 then
          if i < 28 then
            if i < 26 then
              93359375
            else
              if i = 26 then 80859375 else 91796875
          else
            if i < 29 then
              83984375
            else
              if i = 29 then 91796875 else 87500000
        else
          if i < 34 then
            if i < 32 then
              69531250
            else
              if i = 32 then 73437500 else 64062500
          else
            if i < 36 then
              if i = 34 then 58984375 else 56250000
            else
              if i = 36 then 56640625 else 56250000
      else
        if i < 44 then
          if i < 41 then
            if i < 39 then
              73828125
            else
              if i = 39 then 78515625 else 79687500
          else
            if i < 42 then
              70312500
            else
              if i = 42 then 62500000 else 62500000
        else
          if i < 47 then
            if i < 45 then
              61718750
            else
              if i = 45 then 62109375 else 54687500
          else
            if i < 49 then
              if i = 47 then 49804688 else 49023438
            else
              if i = 49 then 45898438 else 42382812
  else if i < 196 then
    0
  else if i < 420 then
    if i < 308 then
      if i < 252 then
        if i < 224 then
          if i < 210 then
            if i < 203 then
              if i < 199 then
                if i < 197 then
                  20898438
                else
                  if i = 197 then 17773438 else 29492188
              else
                if i < 201 then
                  if i = 199 then 39843750 else 0
                else
                  if i = 201 then 47265625 else 43945312
            else
              if i < 206 then
                if i < 204 then
                  44531250
                else
                  if i = 204 then 61328125 else 67187500
              else
                if i < 208 then
                  if i = 206 then 105468750 else 0
                else
                  if i = 208 then 82812500 else 80078125
          else
            if i < 217 then
              if i < 213 then
                if i < 211 then
                  74218750
                else
                  if i = 211 then 79687500 else 82031250
              else
                if i < 215 then
                  if i = 213 then 89843750 else 82421875
                else
                  if i = 215 then 61718750 else 53125000
            else
              if i < 220 then
                if i < 218 then
                  62500000
                else
                  if i = 218 then 51953125 else 34960938
              else
                if i < 222 then
                  if i = 220 then 94921875 else 33007812
                else
                  if i = 222 then 39453125 else 58203125
        else
          if i < 238 then
            if i < 231 then
              if i < 227 then
                if i < 225 then
                  36914062
                else
                  if i = 225 then 40429688 else 46875000
              else
                if i < 229 then
                  if i = 227 then 49023438 else 44335938
                else
                  if i = 229 then 46875000 else 36523438
            else
              if i < 234 then
                if i < 232 then
                  33203125
                else
                  if i = 232 then 21582031 else 50390625
              else
                if i < 236 then
                  if i = 234 then 24707031 else 35937500
                else
                  if i = 236 then 40625000 else 45117188
          else
            if i < 245 then
              if i < 241 then
                if i < 239 then
                  0
                else
                  if i = 239 then 43359375 else 40625000
              else
                if i < 243 then
                  if i = 241 then 34570312 else 31445312
                else
                  if i = 243 then 42968750 else 35156250
            else
              if i < 248 then
                if i < 246 then
                  34570312
                else
                  if i = 246 then 40429688 else 24902344
              else
                if i < 250 then
                  if i = 248 then 33398438 else 24511719
                else
                  if i = 250 then 42382812 else 58593750
      else
        if i < 280 then
          if i < 266 then
            if i < 259 then
              if i < 255 then
                if i < 253 then
                  52343750
                else
                  if i = 253 then 46289062 else 40234375
              else
                if i < 257 then
                  if i = 255 then 49218750 else 47656250
                else
                  if i = 257 then 56640625 else 52734375
            else
              if i < 262 then
                if i < 260 then
                  61328125
                else
                  if i = 260 then 58203125 else 37109375
              else
                if i < 264 then
                  if i = 262 then 25390625 else 49023438
                else
                  if i = 264 then 51171875 else 61328125
          else
            if i < 273 then
              if i < 269 then
                if i < 267 then
                  51953125
                else
                  if i = 267 then 24707031 else 30664062
              else
                if i < 271 then
                  if i = 269 then 60546875 else 59765625
                else
                  if i = 271 then 48828125 else 47265625
            else
              if i < 276 then
                if i < 274 then
                  56250000
                else
                  if i = 274 then 49609375 else 30859375
              else
                if i < 278 then
                  if i = 276 then 40820312 else 47656250
                else
                  if i = 278 then 52734375 else 42187500
        else
          if i < 294 then
            if i < 287 then
              if i < 283 then
                if i < 281 then
                  19433594
                else
                  if i = 281 then 20800781 else 50000000
              else
                if i < 285 then
                  if i = 283 then 55468750 else 47460938
                else
                  if i = 285 then 38476562 else 39648438
            else
              if i < 290 then
                if i < 288 then
                  55078125
                else
                  if i = 288 then 45507812 else 21777344
              else
                if i < 292 then
                  if i = 290 then 31835938 else 53906250
                else
                  if i = 292 then 51953125 else 25976562
          else
            if i < 301 then
              if i < 297 then
                if i < 295 then
                  25781250
                else
                  if i = 295 then 51171875 else 52734375
              else
                if i < 299 then
                  if i = 297 then 52734375 else 37109375
                else
                  if i = 299 then 39453125 else 52734375
            else
              if i < 304 then
                if i < 302 then
                  42773438
                else
                  if i = 302 then 37890625 else 33984375
              else
                if i < 306 then
                  if i = 304 then 46484375 else 52734375
                else
                  if i = 306 then 40625000 else 42773438
    else
      if i < 364 then
        if i < 336 then
          if i < 322 then
            if i < 315 then
              if i < 311 then
                if i < 309 then
                  67968750
                else
                  if i = 309 then 32617188 else 48046875
              else
                if i < 313 then
                  if i = 311 then 31054688 else 42968750
                else
                  if i = 313 then 38085938 else 44140625
            else
              if i < 318 then
                if i < 316 then
                  44335938
                else
                  if i = 316 then 64453125 else 66015625
              else
                if i < 320 then
                  if i = 318 then 35546875 else 25390625
                else
                  if i = 320 then 30078125 else 66796875
          else
            if i < 329 then
              if i < 325 then
                if i < 323 then
                  56640625
                else
                  if i = 323 then 44531250 else 25585938
              else
                if i < 327 then
                  if i = 325 then 36132812 else 34960938
                else
                  if i = 327 then 39257812 else 51953125
            else
              if i < 332 then
                if i < 330 then
                  85546875
                else
                  if i = 330 then 58593750 else 3662109
              else
                if i < 334 then
                  0
                else
                  if i = 334 then 75000000 else 73828125
        else
          if i < 350 then
            if i < 343 then
              if i < 339 then
                if i < 337 then
                  69921875
                else
                  if i = 337 then 27929688 else 45117188
              else
                if i < 341 then
                  if i = 339 then 35546875 else 56250000
                else
                  if i = 341 then 66406250 else 73046875
            else
              if i < 346 then
                if i < 344 then
                  14550781
                else
                  0
              else
                if i < 348 then
                  if i = 346 then 0 else 36328125
                else
                  if i = 348 then 87500000 else 94140625
          else
            if i < 357 then
              if i < 353 then
                if i < 351 then
                  34179688
                else
                  if i = 351 then 65234375 else 48632812
              else
                if i < 355 then
                  if i = 353 then 67968750 else 76171875
                else
                  if i = 355 then 45507812 else 0
            else
              if i < 360 then
                0
              else
                if i < 362 then
                  if i = 360 then 0 else 75781250
                else
                  if i = 362 then 111718750 else 73437500
      else
        if i < 392 then
          if i < 378 then
            if i < 371 then
              if i < 367 then
                if i < 365 then
                  55468750
                else
                  if i = 365 then 95703125 else 85937500
              else
                if i < 369 then
                  if i = 367 then 76562500 else 16406250
                else
                  0
            else
              if i < 374 then
                0
              else
                if i < 376 then
                  if i = 374 then 16503906 else 132031250
                else
                  if i = 376 then 73828125 else 92187500
          else
            if i < 385 then
              if i < 381 then
                if i < 379 then
                  136718750
                else
                  if i = 379 then 72265625 else 32226562
              else
                0
            else
              if i < 388 then
                0
              else
                if i < 390 then
                  if i = 388 then 131250000 else 96093750
                else
                  if i = 390 then 135156250 else 165625000
        else
          if i < 406 then
            if i < 399 then
              0
            else
              if i < 402 then
                if i < 400 then
                  0
                else
                  if i = 400 then 0 else 109375000
              else
                if i < 404 then
                  if i = 402 then 151562500 else 102343750
                else
                  if i = 404 then 48437500 else 0
          else
            if i < 413 then
              0
            else
              if i < 416 then
                if i < 414 then
                  0
                else
                  if i = 414 then 52734375 else 157031250
              else
                if i < 418 then
                  if i = 416 then 112500000 else 49609375
                else
                  0
  else if i < 559 then
    if i < 489 then
      if i < 454 then
        if i < 437 then
          if i < 428 then
            if i < 424 then
              0
            else
              if i < 426 then
                0
              else
                if i = 426 then 0 else 69921875
          else
            if i < 432 then
              if i < 430 then
                if i = 428 then 196093750 else 148437500
              else
                0
            else
              0
        else
          if i < 445 then
            if i < 441 then
              if i < 439 then
                0
              else
                if i = 439 then 0 else 43164062
            else
              if i < 443 then
                if i = 441 then 182812500 else 124218750
              else
                0
          else
            if i < 449 then
              0
            else
              if i < 451 then
                0
              else
                if i < 452 then
                  0
                else
                  if i = 452 then 0 else 33984375
      else
        if i < 471 then
          if i < 462 then
            if i < 458 then
              if i < 456 then
                if i = 454 then 199218750 else 98437500
              else
                0
            else
              0
          else
            if i < 466 then
              0
            else
              if i < 468 then
                if i = 466 then 0 else 191406250
              else
                if i < 469 then
                  91406250
                else
                  0
        else
          if i < 480 then
            0
          else
            if i < 484 then
              if i < 482 then
                if i = 480 then 200000000 else 84765625
              else
                0
            else
              0
    else
      if i < 524 then
        if i < 506 then
          if i < 497 then
            if i < 493 then
              0
            else
              if i < 495 then
                if i = 493 then 171875000 else 71875000
              else
                0
          else
            0
        else
          if i < 515 then
            if i < 510 then
              if i < 508 then
                if i = 506 then 157812500 else 30468750
              else
                0
            else
              0
          else
            if i < 519 then
              0
            else
              if i < 521 then
                if i = 519 then 152343750 else 0
              else
                0
      else
        if i < 541 then
          if i < 532 then
            0
          else
            if i < 536 then
              if i < 534 then
                if i = 532 then 145312500 else 0
              else
                0
            else
              0
        else
          if i < 550 then
            if i < 545 then
              0
            else
              if i < 547 then
                if i = 545 then 120312500 else 0
              else
                0
          else
            if i < 554 then
              0
            else
              if i < 556 then
                0
              else
                if i < 557 then
                  0
                else
                  if i = 557 then 0 else 65625000
  else
    0

private def treeSum (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, lo => f lo
  | d + 1, lo => treeSum f d lo + treeSum f d (lo + 2 ^ d)

private lemma treeSum_eq_sum (f : ℕ → ℕ) (d lo : ℕ) :
    treeSum f d lo = ∑ k ∈ Finset.range (2 ^ d), f (lo + k) := by
  induction d generalizing lo with
  | zero => simp [treeSum]
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    simp only [treeSum]
    rw [hpow, Finset.sum_range_add, ih lo, ih (lo + 2 ^ d)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_assoc]

private theorem heights559Fast_diff_zero :
    treeSum (fun i ↦ if i < 559 then
      if heights559Fast i = heights559Numerator i then 0 else 1 else 0) 10 0 = 0 := by
  decide

/-- Support mask identifying the indices $i < 559$ where the Appendix A weight $a_i$ is nonzero. -/
abbrev isActive559 (i : ℕ) : Bool :=
  i < 51 ∨ (196 ≤ i ∧ i < 420) ∨
    i ∈ ({427, 428, 429, 440, 441, 442, 453, 454, 455, 467, 468,
      480, 481, 493, 494, 506, 507, 519, 532, 545, 558} : Finset ℕ)

theorem isActive559_iff (i : ℕ) :
    isActive559 i ↔ (i < 51 ∨ (196 ≤ i ∧ i < 420) ∨
      i ∈ ({427, 428, 429, 440, 441, 442, 453, 454, 455, 467, 468,
        480, 481, 493, 494, 506, 507, 519, 532, 545, 558} : Finset ℕ)) := by
  unfold isActive559
  simp only [Bool.decide_or, Bool.decide_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

private theorem heights559Fast_inactive_zero :
    treeSum (fun i ↦ if isActive559 i then 0 else heights559Fast i) 10 0 = 0 := by
  decide

theorem heights559Fast_eq (i : ℕ) (hi : i < 559) :
    heights559Fast i = heights559Numerator i := by
  have hsum := heights559Fast_diff_zero
  rw [treeSum_eq_sum, Finset.sum_eq_zero_iff] at hsum
  have hi10 : i ∈ Finset.range (2 ^ 10) := Finset.mem_range.mpr (by omega)
  have h0 := hsum i hi10
  simp only [zero_add, hi, ↓reduceIte, ite_eq_left_iff, one_ne_zero, imp_false, Decidable.not_not]
    at h0
  exact h0

theorem heights559Fast_eq_zero_of_not_active (i : ℕ) (hi : i < 559)
    (hna : ¬ isActive559 i) :
    heights559Fast i = 0 := by
  have hsum := heights559Fast_inactive_zero
  rw [treeSum_eq_sum, Finset.sum_eq_zero_iff] at hsum
  have hi10 : i ∈ Finset.range (2 ^ 10) := Finset.mem_range.mpr (by omega)
  have h0 := hsum i hi10
  simpa [zero_add, hna] using h0

/-- Rational 559-interval height vector $h_i = a_i / 10^8 \in \mathbb{Q}$. -/
def heights559Rat (i : Fin 559) : ℚ :=
  (heights559Numerator i.1 : ℚ) / 100000000

theorem heights559Rat_apply (i : Fin 559) :
    heights559Rat i = (heights559Numerator i.1 : ℚ) / 100000000 := by
  unfold heights559Rat
  rfl

/-- Real 559-interval height vector $h_i \in \mathbb{R}$. -/
noncomputable def heights559 (i : Fin 559) : ℝ :=
  (heights559Rat i : ℝ)

theorem heights559_apply (i : Fin 559) :
    heights559 i = (heights559Rat i : ℝ) := by
  unfold heights559
  rfl

theorem heights559Rat_nonneg (i : Fin 559) :
    0 ≤ heights559Rat i := by
  unfold heights559Rat
  positivity

theorem heights559_nonneg (i : Fin 559) :
    0 ≤ heights559 i := by
  unfold heights559
  exact Rat.cast_nonneg.mpr (heights559Rat_nonneg i)

/-- The 559-interval nonnegative step function $f_{559}$ on $[-1/4, 1/4]$ constructed in
Appendix A. -/
noncomputable def witnessStepFunc559 (x : ℝ) : ℝ :=
  stepFunc heights559 x

theorem witnessStepFunc559_def (x : ℝ) :
    witnessStepFunc559 x = stepFunc heights559 x := by
  unfold witnessStepFunc559
  rfl

theorem witnessStepFunc559_nonneg (x : ℝ) :
    0 ≤ witnessStepFunc559 x :=
  stepFunc_nonneg heights559_nonneg x

theorem witnessStepFunc559_memLp_one :
    MemLp witnessStepFunc559 1 volume :=
  memLp_stepFunc heights559 1

theorem witnessStepFunc559_memLp_two :
    MemLp witnessStepFunc559 2 volume :=
  memLp_stepFunc heights559 2


/-- Balanced binary-tree sum $\sum_{k=0}^{2^d - 1} f(\text{lo} + k)$ of tree height `d`. -/
@[expose] def sumPow2 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, lo => f lo
  | d + 1, lo => sumPow2 f d lo + sumPow2 f d (lo + 2 ^ d)

theorem sumPow2_zero (f : ℕ → ℕ) (lo : ℕ) :
    sumPow2 f 0 lo = f lo := rfl

theorem sumPow2_succ (f : ℕ → ℕ) (d lo : ℕ) :
    sumPow2 f (d + 1) lo = sumPow2 f d lo + sumPow2 f d (lo + 2 ^ d) := rfl

/-- Balanced binary-tree maximum $\max_{0 \le k < 2^d} f(\text{lo} + k)$ of tree height `d`. -/
@[expose] def maxPow2 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, lo => f lo
  | d + 1, lo => max (maxPow2 f d lo) (maxPow2 f d (lo + 2 ^ d))

theorem maxPow2_zero (f : ℕ → ℕ) (lo : ℕ) :
    maxPow2 f 0 lo = f lo := rfl

theorem maxPow2_succ (f : ℕ → ℕ) (d lo : ℕ) :
    maxPow2 f (d + 1) lo = max (maxPow2 f d lo) (maxPow2 f d (lo + 2 ^ d)) := rfl

/-- Evaluates the `k`-th discrete autoconvolution entry $\sum_{i} a_i a_{k-i}$ over `[0, 576)`
as a block-guarded balanced binary-tree sum over active intervals, returning `0` when
`k ≥ 2 * N - 1`. -/
@[expose] def discreteConvEntry (N : ℕ) (a : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k < 2 * N - 1 then
    let g := fun i ↦
      if i < N ∧ i ≤ k ∧ k - i < N then
        let ai := a i
        if ai = 0 then 0 else ai * a (k - i)
      else 0
    let sHead :=
      if k < 50 + N then
        sumPow2 g 5 0 + sumPow2 g 4 32 + (g 48 + g 49 + g 50)
      else 0
    let sMid :=
      if 196 ≤ k ∧ k < 419 + N then
        sumPow2 g 6 196 + sumPow2 g 7 260 + sumPow2 g 5 388
      else 0
    let sTail :=
      if 427 ≤ k then
        g 427 + g 428 + g 429 + g 440 + g 441 + g 442 +
          g 453 + g 454 + g 455 + g 467 + g 468 +
          g 480 + g 481 + g 493 + g 494 + g 506 + g 507 +
          g 519 + g 532 + g 545 + g 558
      else 0
    sHead + sMid + sTail
  else 0

theorem discreteConvEntry_def (N : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    discreteConvEntry N a k =
      if k < 2 * N - 1 then
        let g := fun i ↦
          if i < N ∧ i ≤ k ∧ k - i < N then
            let ai := a i
            if ai = 0 then 0 else ai * a (k - i)
          else 0
        let sHead :=
          if k < 50 + N then
            sumPow2 g 5 0 + sumPow2 g 4 32 + (g 48 + g 49 + g 50)
          else 0
        let sMid :=
          if 196 ≤ k ∧ k < 419 + N then
            sumPow2 g 6 196 + sumPow2 g 7 260 + sumPow2 g 5 388
          else 0
        let sTail :=
          if 427 ≤ k then
            g 427 + g 428 + g 429 + g 440 + g 441 + g 442 +
              g 453 + g 454 + g 455 + g 467 + g 468 +
              g 480 + g 481 + g 493 + g 494 + g 506 + g 507 +
              g 519 + g 532 + g 545 + g 558
          else 0
        sHead + sMid + sTail
      else 0 := rfl

/-- Single-pass balanced binary-tree summary `(first, last, l1, mx, interiorSimp)` of `f` on
`[lo, lo + 2 ^ d)`, evaluating `f k` once per index `k`. -/
@[expose] def certStats (f : ℕ → ℕ) : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | 0, lo =>
    let v := f lo
    (v, v, v, v, 0)
  | d + 1, lo =>
    match certStats f d lo with
    | (fL, lL, l1L, mxL, sL) =>
      match certStats f d (lo + 2 ^ d) with
      | (fR, lR, l1R, mxR, sR) =>
        (fL, lR, l1L + l1R, max mxL mxR, sL + (lL ^ 2 + lL * fR + fR ^ 2) + sR)

/-- Combines adjacent interval summaries `(first, last, l1, mx, interiorSimp)`. -/
@[expose] def mergeStats (sL sR : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  match sL with
  | (fL, lL, l1L, mxL, sLInt) =>
    match sR with
    | (fR, lR, l1R, mxR, sRInt) =>
      (fL, lR, l1L + l1R, max mxL mxR, sLInt + (lL ^ 2 + lL * fR + fR ^ 2) + sRInt)

theorem mergeStats_def (sL sR : ℕ × ℕ × ℕ × ℕ × ℕ) :
    mergeStats sL sR =
      match sL with
      | (fL, lL, l1L, mxL, sLInt) =>
        match sR with
        | (fR, lR, l1R, mxR, sRInt) =>
          (fL, lR, l1L + l1R, max mxL mxR, sLInt + (lL ^ 2 + lL * fR + fR ^ 2) + sRInt) := rfl

theorem certStats_zero_depth (f : ℕ → ℕ) (lo : ℕ) :
    certStats f 0 lo = (f lo, f lo, f lo, f lo, 0) := rfl

theorem certStats_succ_depth (f : ℕ → ℕ) (d lo : ℕ) :
    certStats f (d + 1) lo = mergeStats (certStats f d lo) (certStats f d (lo + 2 ^ d)) := by
  simp only [certStats, mergeStats]

/-- Single-pass certificate verifying that `f : ℕ → ℕ` (supported on `[0, 1120)`)
satisfies the `0.926529` lower bound. -/
@[expose] def evalPow2Cert (f : ℕ → ℕ) : Bool :=
  let s1024 := certStats f 10 0
  let s1088 := mergeStats s1024 (certStats f 6 1024)
  let s1120 := mergeStats s1088 (certStats f 5 1088)
  match mergeStats s1120 (0, 0, 0, 0, 0) with
  | (f0, fLast, l1, mx, sInt) =>
    let simpson := f0 ^ 2 + sInt + fLast ^ 2
    decide (0 < mx ∧ 0 < l1 ∧ 926529 * (3 * mx * l1) ≤ 1000000 * simpson)

theorem evalPow2Cert_def (f : ℕ → ℕ) :
    evalPow2Cert f =
      (let s1024 := certStats f 10 0
      let s1088 := mergeStats s1024 (certStats f 6 1024)
      let s1120 := mergeStats s1088 (certStats f 5 1088)
      match mergeStats s1120 (0, 0, 0, 0, 0) with
      | (f0, fLast, l1, mx, sInt) =>
        let simpson := f0 ^ 2 + sInt + fLast ^ 2
        decide (0 < mx ∧ 0 < l1 ∧ 926529 * (3 * mx * l1) ≤ 1000000 * simpson)) := rfl

/-- Boolean certificate verifying that `discreteConvEntry 559 heights559Fast` satisfies
the `0.926529` bound. -/
@[expose] def verifyWitness559Bound : Bool :=
  evalPow2Cert (discreteConvEntry 559 heights559Fast)

theorem verifyWitness559Bound_def :
    verifyWitness559Bound = evalPow2Cert (discreteConvEntry 559 heights559Fast) := rfl

end Witness559Data

end Papers.arxiv_2508_02803
