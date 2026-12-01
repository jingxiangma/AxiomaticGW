/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Transfer

/-! # Structural agreement of all original source positions with their representative

Each proof checks the marked core and the complete assignment H,E₁,E₁,E₁.
No component value or relation coefficient enters a structural equality.
-/

@[expose] public section
namespace AxiomaticGW.BlowupTwoShiftedPointSources
open GluingExpression
open BlowupTwoLineH (labels)
set_option Elab.async false
set_option maxRecDepth 65536

/-- Entry zero retains all flags. The other entries use the named L24 permutations. -/
private def perm : Fin 23 → Fin 4 ≃ Fin 4 := ![Equiv.refl (Fin 4),
  L24Gluing.flagPermutation0, L24Gluing.flagPermutation1, L24Gluing.flagPermutation2,
  L24Gluing.flagPermutation3, L24Gluing.flagPermutation4, L24Gluing.flagPermutation5,
  L24Gluing.flagPermutation6, L24Gluing.flagPermutation7, L24Gluing.flagPermutation8,
  L24Gluing.flagPermutation9, L24Gluing.flagPermutation10, L24Gluing.flagPermutation11,
  L24Gluing.flagPermutation12, L24Gluing.flagPermutation13, L24Gluing.flagPermutation14,
  L24Gluing.flagPermutation15, L24Gluing.flagPermutation16, L24Gluing.flagPermutation17,
  L24Gluing.flagPermutation18, L24Gluing.flagPermutation19, L24Gluing.flagPermutation20,
  L24Gluing.flagPermutation21]

private theorem align (z : CotangentTerm 2 (Fin 4)) (p q : Fin 23)
    (h : labels ∘ perm p = labels ∘ perm q := by decide +kernel) :
    pack z.expression z.decoration z.labels (labels ∘ perm p) =
      pack z.expression z.decoration z.labels (labels ∘ perm q) := sameStates h

private theorem via (i j : Fin 815) (h : stripped i = stripped j)
    (bound : assigned i = j := by decide +kernel) :
    stripped i = stripped (assigned i) := h.trans (congrArg stripped bound.symm)

private theorem fixed (i : Fin 815) (h : assigned i = i := by decide +kernel) :
    stripped i = stripped (assigned i) := congrArg stripped h.symm

private theorem block0 (k : Fin 32) : agreesAt (0 + k.val) := by
  exact fixed _ (by revert k; decide +kernel)

private theorem block32 (k : Fin 32) : agreesAt (32 + k.val) := by
  exact fixed _ (by revert k; decide +kernel)

private theorem block64 (k : Fin 32) : agreesAt (64 + k.val) := by
  exact fixed _ (by revert k; decide +kernel)

private theorem block96 (k : Fin 32) : agreesAt (96 + k.val) := by
  exact fixed _ (by revert k; decide +kernel)

private theorem block128 (k : Fin 32) : agreesAt (128 + k.val) := by
  fin_cases k
  · exact fixed 128
  · exact fixed 129
  · exact fixed 130
  · exact fixed 131
  · exact fixed 132
  · exact fixed 133
  · exact fixed 134
  · exact fixed 135
  · exact fixed 136
  · exact fixed 137
  · exact fixed 138
  · exact fixed 139
  · exact via 140 121 (align (stripped 121).term 2 1)
  · exact via 141 122 (align (stripped 122).term 2 1)
  · exact via 142 124 (align (stripped 124).term 2 1)
  · exact via 143 126 (align (stripped 126).term 2 1)
  · exact via 144 127 (align (stripped 127).term 2 1)
  · exact via 145 128 (align (stripped 128).term 2 1)
  · exact via 146 129 (align (stripped 129).term 2 1)
  · exact via 147 130 (align (stripped 130).term 12 4)
  · exact via 148 131 (align (stripped 131).term 12 4)
  · exact via 149 132 (align (stripped 132).term 12 4)
  · exact via 150 134 (align (stripped 134).term 12 4)
  · exact via 151 135 (align (stripped 135).term 10 9)
  · exact via 152 137 (align (stripped 137).term 10 9)
  · exact via 153 138 (align (stripped 138).term 10 9)
  · exact via 154 139 (align (stripped 139).term 10 9)
  · exact via 155 121 (align (stripped 121).term 3 1)
  · exact via 156 122 (align (stripped 122).term 3 1)
  · exact via 157 124 (align (stripped 124).term 3 1)
  · exact via 158 126 (align (stripped 126).term 3 1)
  · exact via 159 127 (align (stripped 127).term 3 1)

private theorem block160 (k : Fin 32) : agreesAt (160 + k.val) := by
  fin_cases k
  · exact via 160 128 (align (stripped 128).term 3 1)
  · exact via 161 129 (align (stripped 129).term 3 1)
  · exact via 162 130 (align (stripped 130).term 13 4)
  · exact via 163 131 (align (stripped 131).term 13 4)
  · exact via 164 132 (align (stripped 132).term 13 4)
  · exact via 165 134 (align (stripped 134).term 13 4)
  · exact via 166 135 (align (stripped 135).term 4 9)
  · exact via 167 137 (align (stripped 137).term 4 9)
  · exact via 168 138 (align (stripped 138).term 4 9)
  · exact via 169 139 (align (stripped 139).term 4 9)
  · exact fixed 170
  · exact fixed 171
  · exact fixed 172
  · exact fixed 173
  · exact fixed 174
  · exact fixed 175
  · exact fixed 176
  · exact fixed 177
  · exact fixed 178
  · exact fixed 179
  · exact fixed 180
  · exact fixed 181
  · exact fixed 182
  · exact fixed 183
  · exact fixed 184
  · exact fixed 185
  · exact fixed 186
  · exact fixed 187
  · exact fixed 188
  · exact fixed 189
  · exact fixed 190
  · exact fixed 191

private theorem block192 (k : Fin 32) : agreesAt (192 + k.val) := by
  fin_cases k
  · exact fixed 192
  · exact fixed 193
  · exact fixed 194
  · exact fixed 195
  · exact fixed 196
  · exact fixed 197
  · exact fixed 198
  · exact fixed 199
  · exact fixed 200
  · exact via 201 182 (align (stripped 182).term 6 5)
  · exact via 202 183 (align (stripped 183).term 6 5)
  · exact via 203 184 (align (stripped 184).term 6 5)
  · exact via 204 185 (align (stripped 185).term 6 5)
  · exact via 205 186 (align (stripped 186).term 6 5)
  · exact via 206 187 (align (stripped 187).term 6 5)
  · exact via 207 188 (align (stripped 188).term 6 5)
  · exact via 208 189 (align (stripped 189).term 6 5)
  · exact via 209 190 (align (stripped 190).term 6 5)
  · exact via 210 191 (align (stripped 191).term 15 14)
  · exact via 211 192 (align (stripped 192).term 15 14)
  · exact via 212 193 (align (stripped 193).term 15 14)
  · exact via 213 194 (align (stripped 194).term 15 14)
  · exact via 214 195 (align (stripped 195).term 15 14)
  · exact via 215 196 (align (stripped 196).term 7 11)
  · exact via 216 197 (align (stripped 197).term 7 11)
  · exact via 217 198 (align (stripped 198).term 7 11)
  · exact via 218 199 (align (stripped 199).term 7 11)
  · exact via 219 200 (align (stripped 200).term 7 11)
  · exact fixed 220
  · exact fixed 221
  · exact fixed 222
  · exact fixed 223

private theorem block224 (k : Fin 32) : agreesAt (224 + k.val) := by
  fin_cases k
  · exact fixed 224
  · exact fixed 225
  · exact fixed 226
  · exact fixed 227
  · exact fixed 228
  · exact fixed 229
  · exact fixed 230
  · exact fixed 231
  · exact fixed 232
  · exact via 233 182 (align (stripped 182).term 0 5)
  · exact via 234 183 (align (stripped 183).term 0 5)
  · exact via 235 185 (align (stripped 185).term 0 5)
  · exact via 236 187 (align (stripped 187).term 0 5)
  · exact via 237 188 (align (stripped 188).term 0 5)
  · exact via 238 189 (align (stripped 189).term 0 5)
  · exact via 239 190 (align (stripped 190).term 0 5)
  · exact via 240 191 (align (stripped 191).term 16 14)
  · exact via 241 192 (align (stripped 192).term 16 14)
  · exact via 242 193 (align (stripped 193).term 16 14)
  · exact via 243 195 (align (stripped 195).term 16 14)
  · exact via 244 196 (align (stripped 196).term 8 11)
  · exact via 245 198 (align (stripped 198).term 8 11)
  · exact via 246 199 (align (stripped 199).term 8 11)
  · exact via 247 200 (align (stripped 200).term 8 11)
  · exact via 248 220 (align (stripped 220).term 8 7)
  · exact via 249 221 (align (stripped 221).term 8 7)
  · exact via 250 222 (align (stripped 222).term 8 7)
  · exact via 251 223 (align (stripped 223).term 8 7)
  · exact via 252 224 (align (stripped 224).term 8 7)
  · exact via 253 225 (align (stripped 225).term 8 7)
  · exact via 254 226 (align (stripped 226).term 8 7)
  · exact via 255 228 (align (stripped 228).term 8 7)

private theorem block256 (k : Fin 32) : agreesAt (256 + k.val) := by
  fin_cases k
  · exact via 256 229 (align (stripped 229).term 8 7)
  · exact via 257 230 (align (stripped 230).term 8 7)
  · exact via 258 231 (align (stripped 231).term 8 7)
  · exact via 259 232 (align (stripped 232).term 8 7)
  · exact via 260 220 (align (stripped 220).term 0 7)
  · exact via 261 221 (align (stripped 221).term 0 7)
  · exact via 262 222 (align (stripped 222).term 0 7)
  · exact via 263 223 (align (stripped 223).term 0 7)
  · exact via 264 224 (align (stripped 224).term 0 7)
  · exact via 265 225 (align (stripped 225).term 0 7)
  · exact via 266 226 (align (stripped 226).term 0 7)
  · exact via 267 228 (align (stripped 228).term 0 7)
  · exact via 268 229 (align (stripped 229).term 0 7)
  · exact via 269 230 (align (stripped 230).term 0 7)
  · exact via 270 231 (align (stripped 231).term 0 7)
  · exact via 271 232 (align (stripped 232).term 0 7)
  · exact fixed 272
  · exact fixed 273
  · exact fixed 274
  · exact fixed 275
  · exact fixed 276
  · exact via 277 276 (align (stripped 276).term 17 16)
  · exact fixed 278
  · exact fixed 279
  · exact fixed 280
  · exact fixed 281
  · exact fixed 282
  · exact via 283 276 (align (stripped 276).term 18 16)
  · exact fixed 284
  · exact via 285 279 (align (stripped 279).term 2 1)
  · exact via 286 280 (align (stripped 280).term 2 1)
  · exact via 287 281 (align (stripped 281).term 2 1)

private theorem block288 (k : Fin 32) : agreesAt (288 + k.val) := by
  fin_cases k
  · exact via 288 279 (align (stripped 279).term 3 1)
  · exact via 289 280 (align (stripped 280).term 3 1)
  · exact via 290 281 (align (stripped 281).term 3 1)
  · exact fixed 291
  · exact fixed 292
  · exact fixed 293
  · exact fixed 294
  · exact fixed 295
  · exact fixed 296
  · exact fixed 297
  · exact fixed 298
  · exact fixed 299
  · exact via 300 296 (align (stripped 296).term 6 5)
  · exact via 301 297 (align (stripped 297).term 6 5)
  · exact via 302 298 (align (stripped 298).term 6 5)
  · exact via 303 299 (align (stripped 299).term 6 5)
  · exact fixed 304
  · exact fixed 305
  · exact fixed 306
  · exact fixed 307
  · exact via 308 296 (align (stripped 296).term 0 5)
  · exact via 309 298 (align (stripped 298).term 0 5)
  · exact via 310 299 (align (stripped 299).term 0 5)
  · exact via 311 304 (align (stripped 304).term 8 7)
  · exact via 312 305 (align (stripped 305).term 8 7)
  · exact via 313 306 (align (stripped 306).term 8 7)
  · exact via 314 307 (align (stripped 307).term 8 7)
  · exact via 315 304 (align (stripped 304).term 0 7)
  · exact via 316 305 (align (stripped 305).term 0 7)
  · exact via 317 306 (align (stripped 306).term 0 7)
  · exact via 318 307 (align (stripped 307).term 0 7)
  · exact fixed 319

private theorem block320 (k : Fin 32) : agreesAt (320 + k.val) := by
  fin_cases k
  · exact fixed 320
  · exact fixed 321
  · exact fixed 322
  · exact fixed 323
  · exact fixed 324
  · exact fixed 325
  · exact via 326 323 (align (stripped 323).term 20 19)
  · exact via 327 324 (align (stripped 324).term 20 19)
  · exact via 328 325 (align (stripped 325).term 20 19)
  · exact fixed 329
  · exact fixed 330
  · exact fixed 331
  · exact fixed 332
  · exact fixed 333
  · exact fixed 334
  · exact fixed 335
  · exact fixed 336
  · exact fixed 337
  · exact fixed 338
  · exact fixed 339
  · exact via 340 336 (align (stripped 336).term 16 15)
  · exact via 341 337 (align (stripped 337).term 16 15)
  · exact via 342 338 (align (stripped 338).term 16 15)
  · exact via 343 339 (align (stripped 339).term 16 15)
  · exact via 344 323 (align (stripped 323).term 1 19)
  · exact via 345 324 (align (stripped 324).term 1 19)
  · exact via 346 325 (align (stripped 325).term 1 19)
  · exact via 347 323 (align (stripped 323).term 21 19)
  · exact via 348 324 (align (stripped 324).term 21 19)
  · exact via 349 325 (align (stripped 325).term 21 19)
  · exact via 350 329 (align (stripped 329).term 12 13)
  · exact via 351 330 (align (stripped 330).term 12 13)

private theorem block352 (k : Fin 32) : agreesAt (352 + k.val) := by
  fin_cases k
  · exact via 352 331 (align (stripped 331).term 12 13)
  · exact via 353 332 (align (stripped 332).term 12 13)
  · exact via 354 333 (align (stripped 333).term 17 16)
  · exact via 355 334 (align (stripped 334).term 17 16)
  · exact via 356 335 (align (stripped 335).term 17 16)
  · exact via 357 336 (align (stripped 336).term 14 15)
  · exact via 358 337 (align (stripped 337).term 14 15)
  · exact via 359 338 (align (stripped 338).term 14 15)
  · exact via 360 339 (align (stripped 339).term 14 15)
  · exact fixed 361
  · exact fixed 362
  · exact fixed 363
  · exact fixed 364
  · exact via 365 323 (align (stripped 323).term 2 19)
  · exact via 366 323 (align (stripped 323).term 3 19)
  · exact via 367 329 (align (stripped 329).term 4 13)
  · exact via 368 330 (align (stripped 330).term 4 13)
  · exact via 369 331 (align (stripped 331).term 4 13)
  · exact via 370 332 (align (stripped 332).term 4 13)
  · exact via 371 361 (align (stripped 361).term 10 9)
  · exact via 372 362 (align (stripped 362).term 10 9)
  · exact via 373 363 (align (stripped 363).term 10 9)
  · exact via 374 361 (align (stripped 361).term 4 9)
  · exact via 375 362 (align (stripped 362).term 4 9)
  · exact via 376 363 (align (stripped 363).term 4 9)
  · exact fixed 377
  · exact fixed 378
  · exact fixed 379
  · exact fixed 380
  · exact fixed 381
  · exact fixed 382
  · exact fixed 383

private theorem block384 (k : Fin 32) : agreesAt (384 + k.val) := by
  fin_cases k
  · exact via 384 377 (align (stripped 377).term 10 9)
  · exact via 385 378 (align (stripped 378).term 10 9)
  · exact via 386 379 (align (stripped 379).term 2 1)
  · exact via 387 380 (align (stripped 380).term 2 1)
  · exact via 388 381 (align (stripped 381).term 6 0)
  · exact via 389 382 (align (stripped 382).term 6 0)
  · exact via 390 383 (align (stripped 383).term 2 1)
  · exact via 391 377 (align (stripped 377).term 4 9)
  · exact via 392 378 (align (stripped 378).term 4 9)
  · exact via 393 379 (align (stripped 379).term 3 1)
  · exact via 394 380 (align (stripped 380).term 3 1)
  · exact via 395 381 (align (stripped 381).term 5 0)
  · exact via 396 382 (align (stripped 382).term 5 0)
  · exact via 397 383 (align (stripped 383).term 3 1)
  · exact fixed 398
  · exact fixed 399
  · exact fixed 400
  · exact via 401 399 (align (stripped 399).term 5 11)
  · exact via 402 400 (align (stripped 400).term 5 11)
  · exact fixed 403
  · exact via 404 399 (align (stripped 399).term 7 11)
  · exact via 405 400 (align (stripped 400).term 7 11)
  · exact via 406 399 (align (stripped 399).term 6 11)
  · exact via 407 400 (align (stripped 400).term 6 11)
  · exact via 408 403 (align (stripped 403).term 6 5)
  · exact fixed 409
  · exact via 410 399 (align (stripped 399).term 8 11)
  · exact via 411 400 (align (stripped 400).term 8 11)
  · exact via 412 399 (align (stripped 399).term 0 11)
  · exact via 413 400 (align (stripped 400).term 0 11)
  · exact via 414 403 (align (stripped 403).term 0 5)
  · exact via 415 409 (align (stripped 409).term 8 7)

private theorem block416 (k : Fin 32) : agreesAt (416 + k.val) := by
  fin_cases k
  · exact via 416 409 (align (stripped 409).term 0 7)
  · exact fixed 417
  · exact fixed 418
  · exact fixed 419
  · exact fixed 420
  · exact fixed 421
  · exact fixed 422
  · exact fixed 423
  · exact fixed 424
  · exact fixed 425
  · exact fixed 426
  · exact via 427 417 (align (stripped 417).term 2 1)
  · exact via 428 418 (align (stripped 418).term 12 4)
  · exact via 429 419 (align (stripped 419).term 10 9)
  · exact via 430 420 (align (stripped 420).term 8 7)
  · exact via 431 421 (align (stripped 421).term 2 1)
  · exact via 432 422 (align (stripped 422).term 6 0)
  · exact via 433 423 (align (stripped 423).term 2 1)
  · exact via 434 424 (align (stripped 424).term 10 9)
  · exact via 435 425 (align (stripped 425).term 2 1)
  · exact via 436 426 (align (stripped 426).term 12 4)
  · exact via 437 417 (align (stripped 417).term 3 1)
  · exact via 438 418 (align (stripped 418).term 13 4)
  · exact via 439 419 (align (stripped 419).term 4 9)
  · exact via 440 420 (align (stripped 420).term 0 7)
  · exact via 441 421 (align (stripped 421).term 3 1)
  · exact via 442 422 (align (stripped 422).term 5 0)
  · exact via 443 423 (align (stripped 423).term 3 1)
  · exact via 444 424 (align (stripped 424).term 4 9)
  · exact via 445 425 (align (stripped 425).term 3 1)
  · exact via 446 426 (align (stripped 426).term 13 4)
  · exact fixed 447

private theorem block448 (k : Fin 32) : agreesAt (448 + k.val) := by
  fin_cases k
  · exact fixed 448
  · exact fixed 449
  · exact fixed 450
  · exact fixed 451
  · exact fixed 452
  · exact via 453 451 (align (stripped 451).term 22 14)
  · exact via 454 452 (align (stripped 452).term 5 11)
  · exact fixed 455
  · exact fixed 456
  · exact fixed 457
  · exact via 458 457 (align (stripped 457).term 5 11)
  · exact fixed 459
  · exact via 460 450 (align (stripped 450).term 6 5)
  · exact via 461 451 (align (stripped 451).term 15 14)
  · exact via 462 452 (align (stripped 452).term 7 11)
  · exact via 463 451 (align (stripped 451).term 18 14)
  · exact via 464 452 (align (stripped 452).term 6 11)
  · exact via 465 455 (align (stripped 455).term 2 3)
  · exact via 466 456 (align (stripped 456).term 6 5)
  · exact via 467 457 (align (stripped 457).term 7 11)
  · exact via 468 457 (align (stripped 457).term 6 11)
  · exact via 469 459 (align (stripped 459).term 15 14)
  · exact fixed 470
  · exact fixed 471
  · exact fixed 472
  · exact via 473 450 (align (stripped 450).term 0 5)
  · exact via 474 451 (align (stripped 451).term 16 14)
  · exact via 475 452 (align (stripped 452).term 8 11)
  · exact via 476 451 (align (stripped 451).term 17 14)
  · exact via 477 452 (align (stripped 452).term 0 11)
  · exact via 478 455 (align (stripped 455).term 1 3)
  · exact via 479 456 (align (stripped 456).term 0 5)

private theorem block480 (k : Fin 32) : agreesAt (480 + k.val) := by
  fin_cases k
  · exact via 480 457 (align (stripped 457).term 8 11)
  · exact via 481 457 (align (stripped 457).term 0 11)
  · exact via 482 459 (align (stripped 459).term 16 14)
  · exact via 483 470 (align (stripped 470).term 8 7)
  · exact via 484 471 (align (stripped 471).term 17 18)
  · exact via 485 472 (align (stripped 472).term 8 7)
  · exact via 486 470 (align (stripped 470).term 0 7)
  · exact via 487 471 (align (stripped 471).term 16 18)
  · exact via 488 472 (align (stripped 472).term 0 7)
  · exact fixed 489
  · exact via 490 489 (align (stripped 489).term 2 1)
  · exact via 491 489 (align (stripped 489).term 3 1)
  · exact fixed 492
  · exact fixed 493
  · exact via 494 493 (align (stripped 493).term 6 5)
  · exact fixed 495
  · exact via 496 493 (align (stripped 493).term 0 5)
  · exact via 497 495 (align (stripped 495).term 8 7)
  · exact via 498 495 (align (stripped 495).term 0 7)
  · exact fixed 499
  · exact fixed 500
  · exact fixed 501
  · exact fixed 502
  · exact via 503 499 (align (stripped 499).term 2 1)
  · exact via 504 500 (align (stripped 500).term 2 1)
  · exact via 505 501 (align (stripped 501).term 2 1)
  · exact via 506 499 (align (stripped 499).term 3 1)
  · exact via 507 500 (align (stripped 500).term 3 1)
  · exact via 508 501 (align (stripped 501).term 3 1)
  · exact fixed 509
  · exact fixed 510
  · exact fixed 511

private theorem block512 (k : Fin 32) : agreesAt (512 + k.val) := by
  fin_cases k
  · exact fixed 512
  · exact fixed 513
  · exact fixed 514
  · exact fixed 515
  · exact fixed 516
  · exact fixed 517
  · exact fixed 518
  · exact via 519 515 (align (stripped 515).term 6 5)
  · exact via 520 516 (align (stripped 516).term 6 5)
  · exact via 521 517 (align (stripped 517).term 6 5)
  · exact via 522 518 (align (stripped 518).term 6 5)
  · exact fixed 523
  · exact fixed 524
  · exact fixed 525
  · exact fixed 526
  · exact fixed 527
  · exact fixed 528
  · exact via 529 515 (align (stripped 515).term 0 5)
  · exact via 530 516 (align (stripped 516).term 0 5)
  · exact via 531 517 (align (stripped 517).term 0 5)
  · exact via 532 523 (align (stripped 523).term 8 7)
  · exact via 533 524 (align (stripped 524).term 8 7)
  · exact via 534 525 (align (stripped 525).term 8 7)
  · exact via 535 526 (align (stripped 526).term 8 7)
  · exact via 536 527 (align (stripped 527).term 8 7)
  · exact via 537 528 (align (stripped 528).term 8 7)
  · exact via 538 523 (align (stripped 523).term 0 7)
  · exact via 539 524 (align (stripped 524).term 0 7)
  · exact via 540 525 (align (stripped 525).term 0 7)
  · exact via 541 526 (align (stripped 526).term 0 7)
  · exact via 542 527 (align (stripped 527).term 0 7)
  · exact via 543 528 (align (stripped 528).term 0 7)

private theorem block544 (k : Fin 32) : agreesAt (544 + k.val) := by
  fin_cases k
  · exact fixed 544
  · exact fixed 545
  · exact fixed 546
  · exact fixed 547
  · exact fixed 548
  · exact via 549 548 (align (stripped 548).term 17 16)
  · exact fixed 550
  · exact fixed 551
  · exact fixed 552
  · exact fixed 553
  · exact fixed 554
  · exact via 555 548 (align (stripped 548).term 18 16)
  · exact fixed 556
  · exact via 557 550 (align (stripped 550).term 2 1)
  · exact via 558 551 (align (stripped 551).term 2 1)
  · exact via 559 552 (align (stripped 552).term 2 1)
  · exact via 560 553 (align (stripped 553).term 2 1)
  · exact via 561 550 (align (stripped 550).term 3 1)
  · exact via 562 551 (align (stripped 551).term 3 1)
  · exact via 563 552 (align (stripped 552).term 3 1)
  · exact via 564 553 (align (stripped 553).term 3 1)
  · exact fixed 565
  · exact fixed 566
  · exact fixed 567
  · exact fixed 568
  · exact fixed 569
  · exact fixed 570
  · exact fixed 571
  · exact fixed 572
  · exact fixed 573
  · exact via 574 570 (align (stripped 570).term 6 5)
  · exact via 575 571 (align (stripped 571).term 6 5)

private theorem block576 (k : Fin 32) : agreesAt (576 + k.val) := by
  fin_cases k
  · exact via 576 572 (align (stripped 572).term 6 5)
  · exact via 577 573 (align (stripped 573).term 6 5)
  · exact fixed 578
  · exact fixed 579
  · exact fixed 580
  · exact fixed 581
  · exact via 582 570 (align (stripped 570).term 0 5)
  · exact via 583 571 (align (stripped 571).term 0 5)
  · exact via 584 572 (align (stripped 572).term 0 5)
  · exact via 585 573 (align (stripped 573).term 0 5)
  · exact via 586 578 (align (stripped 578).term 8 7)
  · exact via 587 579 (align (stripped 579).term 8 7)
  · exact via 588 580 (align (stripped 580).term 8 7)
  · exact via 589 581 (align (stripped 581).term 8 7)
  · exact via 590 578 (align (stripped 578).term 0 7)
  · exact via 591 579 (align (stripped 579).term 0 7)
  · exact via 592 580 (align (stripped 580).term 0 7)
  · exact via 593 581 (align (stripped 581).term 0 7)
  · exact fixed 594
  · exact fixed 595
  · exact fixed 596
  · exact fixed 597
  · exact fixed 598
  · exact fixed 599
  · exact fixed 600
  · exact fixed 601
  · exact fixed 602
  · exact fixed 603
  · exact fixed 604
  · exact fixed 605
  · exact via 606 602 (align (stripped 602).term 17 16)
  · exact via 607 603 (align (stripped 603).term 17 16)

private theorem block608 (k : Fin 32) : agreesAt (608 + k.val) := by
  fin_cases k
  · exact via 608 604 (align (stripped 604).term 17 16)
  · exact via 609 605 (align (stripped 605).term 17 16)
  · exact fixed 610
  · exact fixed 611
  · exact fixed 612
  · exact fixed 613
  · exact via 614 602 (align (stripped 602).term 18 16)
  · exact via 615 603 (align (stripped 603).term 18 16)
  · exact via 616 604 (align (stripped 604).term 18 16)
  · exact via 617 605 (align (stripped 605).term 18 16)
  · exact via 618 610 (align (stripped 610).term 2 1)
  · exact via 619 611 (align (stripped 611).term 2 1)
  · exact via 620 612 (align (stripped 612).term 2 1)
  · exact via 621 613 (align (stripped 613).term 2 1)
  · exact via 622 610 (align (stripped 610).term 3 1)
  · exact via 623 611 (align (stripped 611).term 3 1)
  · exact via 624 612 (align (stripped 612).term 3 1)
  · exact via 625 613 (align (stripped 613).term 3 1)
  · exact fixed 626
  · exact fixed 627
  · exact fixed 628
  · exact fixed 629
  · exact fixed 630
  · exact fixed 631
  · exact fixed 632
  · exact fixed 633
  · exact fixed 634
  · exact fixed 635
  · exact fixed 636
  · exact fixed 637
  · exact via 638 634 (align (stripped 634).term 6 5)
  · exact via 639 635 (align (stripped 635).term 6 5)

private theorem block640 (k : Fin 32) : agreesAt (640 + k.val) := by
  fin_cases k
  · exact via 640 636 (align (stripped 636).term 6 5)
  · exact via 641 637 (align (stripped 637).term 6 5)
  · exact fixed 642
  · exact fixed 643
  · exact fixed 644
  · exact fixed 645
  · exact via 646 634 (align (stripped 634).term 0 5)
  · exact via 647 635 (align (stripped 635).term 0 5)
  · exact via 648 636 (align (stripped 636).term 0 5)
  · exact via 649 637 (align (stripped 637).term 0 5)
  · exact via 650 642 (align (stripped 642).term 8 7)
  · exact via 651 643 (align (stripped 643).term 8 7)
  · exact via 652 644 (align (stripped 644).term 8 7)
  · exact via 653 645 (align (stripped 645).term 8 7)
  · exact via 654 642 (align (stripped 642).term 0 7)
  · exact via 655 643 (align (stripped 643).term 0 7)
  · exact via 656 644 (align (stripped 644).term 0 7)
  · exact via 657 645 (align (stripped 645).term 0 7)
  · exact fixed 658
  · exact fixed 659
  · exact fixed 660
  · exact fixed 661
  · exact fixed 662
  · exact fixed 663
  · exact fixed 664
  · exact fixed 665
  · exact fixed 666
  · exact fixed 667
  · exact fixed 668
  · exact fixed 669
  · exact fixed 670
  · exact fixed 671

private theorem block672 (k : Fin 32) : agreesAt (672 + k.val) := by
  fin_cases k
  · exact fixed 672
  · exact fixed 673
  · exact fixed 674
  · exact fixed 675
  · exact fixed 676
  · exact fixed 677
  · exact fixed 678
  · exact fixed 679
  · exact fixed 680
  · exact via 681 662 (align (stripped 662).term 10 9)
  · exact via 682 663 (align (stripped 663).term 2 1)
  · exact via 683 664 (align (stripped 664).term 6 0)
  · exact via 684 665 (align (stripped 665).term 2 1)
  · exact via 685 666 (align (stripped 666).term 2 1)
  · exact via 686 667 (align (stripped 667).term 10 9)
  · exact via 687 668 (align (stripped 668).term 10 9)
  · exact via 688 669 (align (stripped 669).term 2 1)
  · exact via 689 670 (align (stripped 670).term 2 1)
  · exact via 690 671 (align (stripped 671).term 2 1)
  · exact via 691 672 (align (stripped 672).term 2 1)
  · exact via 692 673 (align (stripped 673).term 2 1)
  · exact via 693 674 (align (stripped 674).term 2 1)
  · exact via 694 675 (align (stripped 675).term 12 4)
  · exact via 695 676 (align (stripped 676).term 10 9)
  · exact via 696 677 (align (stripped 677).term 8 7)
  · exact via 697 678 (align (stripped 678).term 2 1)
  · exact via 698 679 (align (stripped 679).term 6 0)
  · exact via 699 680 (align (stripped 680).term 2 1)
  · exact via 700 662 (align (stripped 662).term 4 9)
  · exact via 701 663 (align (stripped 663).term 3 1)
  · exact via 702 664 (align (stripped 664).term 5 0)
  · exact via 703 665 (align (stripped 665).term 3 1)

private theorem block704 (k : Fin 32) : agreesAt (704 + k.val) := by
  fin_cases k
  · exact via 704 666 (align (stripped 666).term 3 1)
  · exact via 705 667 (align (stripped 667).term 4 9)
  · exact via 706 668 (align (stripped 668).term 4 9)
  · exact via 707 669 (align (stripped 669).term 3 1)
  · exact via 708 670 (align (stripped 670).term 3 1)
  · exact via 709 671 (align (stripped 671).term 3 1)
  · exact via 710 672 (align (stripped 672).term 3 1)
  · exact via 711 673 (align (stripped 673).term 3 1)
  · exact via 712 674 (align (stripped 674).term 3 1)
  · exact via 713 675 (align (stripped 675).term 13 4)
  · exact via 714 676 (align (stripped 676).term 4 9)
  · exact via 715 677 (align (stripped 677).term 0 7)
  · exact via 716 678 (align (stripped 678).term 3 1)
  · exact via 717 679 (align (stripped 679).term 5 0)
  · exact via 718 680 (align (stripped 680).term 3 1)
  · exact fixed 719
  · exact fixed 720
  · exact fixed 721
  · exact fixed 722
  · exact fixed 723
  · exact fixed 724
  · exact fixed 725
  · exact fixed 726
  · exact fixed 727
  · exact via 728 727 (align (stripped 727).term 5 11)
  · exact fixed 729
  · exact fixed 730
  · exact fixed 731
  · exact fixed 732
  · exact via 733 731 (align (stripped 731).term 5 11)
  · exact via 734 732 (align (stripped 732).term 5 11)
  · exact fixed 735

private theorem block736 (k : Fin 32) : agreesAt (736 + k.val) := by
  fin_cases k
  · exact fixed 736
  · exact fixed 737
  · exact fixed 738
  · exact fixed 739
  · exact fixed 740
  · exact via 741 739 (align (stripped 739).term 22 14)
  · exact via 742 740 (align (stripped 740).term 5 11)
  · exact fixed 743
  · exact fixed 744
  · exact via 745 727 (align (stripped 727).term 7 11)
  · exact via 746 727 (align (stripped 727).term 6 11)
  · exact via 747 729 (align (stripped 729).term 6 5)
  · exact via 748 730 (align (stripped 730).term 6 5)
  · exact via 749 731 (align (stripped 731).term 7 11)
  · exact via 750 732 (align (stripped 732).term 7 11)
  · exact via 751 731 (align (stripped 731).term 6 11)
  · exact via 752 732 (align (stripped 732).term 6 11)
  · exact via 753 735 (align (stripped 735).term 6 5)
  · exact via 754 736 (align (stripped 736).term 6 5)
  · exact via 755 737 (align (stripped 737).term 6 5)
  · exact via 756 738 (align (stripped 738).term 6 5)
  · exact via 757 739 (align (stripped 739).term 15 14)
  · exact via 758 740 (align (stripped 740).term 7 11)
  · exact via 759 739 (align (stripped 739).term 18 14)
  · exact via 760 740 (align (stripped 740).term 6 11)
  · exact via 761 743 (align (stripped 743).term 2 3)
  · exact via 762 744 (align (stripped 744).term 6 5)
  · exact fixed 763
  · exact fixed 764
  · exact fixed 765
  · exact fixed 766
  · exact fixed 767

private theorem block768 (k : Fin 32) : agreesAt (768 + k.val) := by
  fin_cases k
  · exact fixed 768
  · exact fixed 769
  · exact fixed 770
  · exact via 771 727 (align (stripped 727).term 8 11)
  · exact via 772 727 (align (stripped 727).term 0 11)
  · exact via 773 729 (align (stripped 729).term 0 5)
  · exact via 774 730 (align (stripped 730).term 0 5)
  · exact via 775 731 (align (stripped 731).term 8 11)
  · exact via 776 732 (align (stripped 732).term 8 11)
  · exact via 777 731 (align (stripped 731).term 0 11)
  · exact via 778 732 (align (stripped 732).term 0 11)
  · exact via 779 735 (align (stripped 735).term 0 5)
  · exact via 780 736 (align (stripped 736).term 0 5)
  · exact via 781 737 (align (stripped 737).term 0 5)
  · exact via 782 738 (align (stripped 738).term 0 5)
  · exact via 783 739 (align (stripped 739).term 16 14)
  · exact via 784 740 (align (stripped 740).term 8 11)
  · exact via 785 739 (align (stripped 739).term 17 14)
  · exact via 786 740 (align (stripped 740).term 0 11)
  · exact via 787 743 (align (stripped 743).term 1 3)
  · exact via 788 744 (align (stripped 744).term 0 5)
  · exact via 789 763 (align (stripped 763).term 8 7)
  · exact via 790 764 (align (stripped 764).term 8 7)
  · exact via 791 765 (align (stripped 765).term 8 7)
  · exact via 792 766 (align (stripped 766).term 8 7)
  · exact via 793 767 (align (stripped 767).term 8 7)
  · exact via 794 768 (align (stripped 768).term 8 7)
  · exact via 795 769 (align (stripped 769).term 17 18)
  · exact via 796 770 (align (stripped 770).term 8 7)
  · exact via 797 763 (align (stripped 763).term 0 7)
  · exact via 798 764 (align (stripped 764).term 0 7)
  · exact via 799 765 (align (stripped 765).term 0 7)

private theorem block800 (k : Fin 15) : agreesAt (800 + k.val) := by
  fin_cases k
  · exact via 800 766 (align (stripped 766).term 0 7)
  · exact via 801 767 (align (stripped 767).term 0 7)
  · exact via 802 768 (align (stripped 768).term 0 7)
  · exact via 803 769 (align (stripped 769).term 16 18)
  · exact via 804 770 (align (stripped 770).term 0 7)
  · exact fixed 805
  · exact via 806 805 (align (stripped 805).term 2 1)
  · exact via 807 805 (align (stripped 805).term 3 1)
  · exact fixed 808
  · exact fixed 809
  · exact via 810 809 (align (stripped 809).term 6 5)
  · exact fixed 811
  · exact via 812 809 (align (stripped 809).term 0 5)
  · exact via 813 811 (align (stripped 811).term 8 7)
  · exact via 814 811 (align (stripped 811).term 0 7)

/-- The complete checked relabelling frame for the original 815 signed positions. -/
theorem agreement (j : Fin 815) : stripped j = stripped (assigned j) := by
  have all : ∀ k : Fin 815, agreesAt (0 + k.val) := by
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 0)
      (size := 32) (tail := 783) block0
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 32)
      (size := 32) (tail := 751) block32
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 64)
      (size := 32) (tail := 719) block64
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 96)
      (size := 32) (tail := 687) block96
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 128)
      (size := 32) (tail := 655) block128
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 160)
      (size := 32) (tail := 623) block160
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 192)
      (size := 32) (tail := 591) block192
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 224)
      (size := 32) (tail := 559) block224
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 256)
      (size := 32) (tail := 527) block256
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 288)
      (size := 32) (tail := 495) block288
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 320)
      (size := 32) (tail := 463) block320
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 352)
      (size := 32) (tail := 431) block352
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 384)
      (size := 32) (tail := 399) block384
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 416)
      (size := 32) (tail := 367) block416
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 448)
      (size := 32) (tail := 335) block448
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 480)
      (size := 32) (tail := 303) block480
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 512)
      (size := 32) (tail := 271) block512
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 544)
      (size := 32) (tail := 239) block544
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 576)
      (size := 32) (tail := 207) block576
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 608)
      (size := 32) (tail := 175) block608
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 640)
      (size := 32) (tail := 143) block640
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 672)
      (size := 32) (tail := 111) block672
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 704)
      (size := 32) (tail := 79) block704
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 736)
      (size := 32) (tail := 47) block736
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := agreesAt) (start := 768)
      (size := 32) (tail := 15) block768
    exact block800
  have hj : Fin.ofNat 815 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simpa only [agreesAt, Nat.zero_add, hj] using all j

end AxiomaticGW.BlowupTwoShiftedPointSources
